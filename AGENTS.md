# wasmkernel: the wasmtime host

This repository was split out of unkernel's `rust/` folder, so the machine crate is `crates/wasmkernel` now (a workspace member under `crates/`). Paths of the form `.agents/*.md`, `js/...` and `vendor/...` in this file and in the sources name unkernel's checkout (https://github.com/pithings/unkernel), not this repository; `UNKERNEL_DIR` names that checkout for the two tests that read it (`cli::tests::every_flag_of_js_cli_is_parsed_or_refused_by_name` and `exit_codes_on_the_real_kernel` in `crates/wasmkernel/tests/cli.rs`), which fail without it. The `kernel/` folder here holds the kernel fix and its build script (`kernel/README.md`).

`wasmkernel` is a second host for the kernel, beside the SDK: a
Rust program that embeds wasmtime 48 and runs the same kernel file,
unchanged, on one CPU or, with `--cpus N`, on up to 16, with kwemu's JIT. It is experimental: it boots
Alpine and Debian, attaches disk images and the data disk, has the network
of `js/cli.ts` (a user-mode NAT of TCP and UDP over the host's sockets, or
through a Wisp server) and the guest channel (vsock, over which the guest's
kwtty runs programs, terminals and TCP connects; port forwards; 9p mounts;
host commands; WASI programs; a raw vsock API; `fetch`), kwshm, and passes
kwtest and abitest, saves and restores snapshots; it has none of the desktop devices yet (Not there yet, below). It
catches up with upstream's main d972500 and has the server parts the
library embeds: guest HTTP to chosen names answered by host code, a policy
that asks by server name before a guest connection leaves, and a WebSocket
client to a server in the guest (Network wrappers and Guest channel,
below). Its CLI takes a subset of
the flags of `js/cli.ts`, with their names and meanings; `--help` lists
them, and the differences are below. The library has `Machine`, a running
machine that Rust code can embed and run programs in (Guest channel,
below). The workspace's crates share one version and go to crates.io together
(`cargo publish --workspace`). It targets macOS and Linux on arm64
and x86_64, and needs Rust 1.95 or later (wasmtime's floor).

```sh
cargo build --release
target/release/wasmkernel                      # Alpine; Ctrl-] quits
target/release/wasmkernel --distro none        # the base shell
target/release/wasmkernel --data my-data.img   # changes persist on a /data disk
```

From the root of a source checkout these boot its bundle and its
`vendor/build/distro/` images; elsewhere the kernel and the images come
from the GitHub release (Distro images and the default kernel, below).

## Workspace and dependency rules

```text
Cargo.toml            virtual workspace: members, [workspace.package], [workspace.dependencies], profiles
Cargo.lock  README.md  AGENTS.md  LICENSE  .gitignore
kernel/               patches/ (GPL-2.0-only; 0004 GPL-2.0-or-later, see kernel/README.md): set Q is 0001, set R adds 0002 (wkcpu), 0003 (vDSO) and 0004 (fences kept); build.sh (SET=Q|R), SHA256SUMS (Q), SHA256SUMS.R, README
assets/               the logo: SVG for each GitHub theme, the mark alone, make-logo.py (the pixel grid), make-wordmark.py and wordmark.json (the name as Inter Bold outlines)
crates/
  wasmkernel/         the machine and the `wasmkernel` command
  wasmkernel-sandbox/ named sandboxes, no async runtime
  wasmkernel-wit/     wit/sandbox.wit, the host binding, fixtures/agent-p3 (a guest component for tests)
  wasmkernel-guest/   the guest API for wasm agents; wit-wasmcloud/sandbox.wit (the same WIT under the wasmcloud name)
  wasmkernel-lane/    the native lane: the guest's user code on the real CPU (Hypervisor.framework)
  wasmkernel-server/  the local HTTP service that runs sandboxes for several accounts, with plans, caps and usage records
examples/
  native-agent/       its own [workspace], path dependencies
  wasm-agent/         a guest component, its own [workspace]
  wasm-host/          a plain wasmtime host, its own [workspace]
integrations/
  golem-compute/      the Golem tool `compute` (calls wasmkernel-server), its own [workspace], golem.yaml
```

- One `wasmtime = "=48.0.10"` in `[workspace.dependencies]` is the exact pin (R7) for every crate.
- `default-members` holds the five host crates. The guest crate is a member that is built with `--target wasm32-wasip2`, because its imports exist only in wasm.
- The examples are separate workspaces with path dependencies, so each builds as a user's project would and their own dependencies (wasmtime-wasi, tokio) stay out of the library's lock.

| Crate | Depends on | Never |
|---|---|---|
| `wasmkernel` | wasmtime, libc, wasmkernel-lane, sha2, flate2, serde_json, ureq (rustls), mio, tungstenite, rustls, webpki-roots, zstd (optional) | tokio, async-std, smol, futures-executor, any wash or wasmcloud crate |
| `wasmkernel-sandbox` | `wasmkernel` (feature `zstd`), `tracing` (features `std`, `log`), serde_json, sha2, flate2 | the same |
| `wasmkernel-wit` | `wasmkernel-sandbox`, wasmtime (`component-model`, `component-model-async`), tokio (`rt`, `sync`) | any wash or wasmcloud crate |
| `wasmkernel-server` | `wasmkernel` (the resolver seam), `wasmkernel-sandbox`, tokio (`rt-multi-thread`, `macros`, `signal`, `time`, `net`), axum, hyper (`client`, `http1`), hyper-util (`tokio`), serde, serde_json, toml, sha2, getrandom, ring, ureq (rustls), httparse, tar (no default features), tokio-rustls (no default features; `ring`, `tls12`, `logging`), libc (Unix), landlock and seccompiler (Linux) | any wash or wasmcloud crate |
| `wasmkernel-guest` | wit-bindgen 0.60 (`async-spawn`, `inter-task-wakeup`), futures | |
| `wasmkernel-lane` | libc | any wasmtime type, any other crate, a non-MIT dependency |

The check enforces the first two rows: for `wasmkernel` and `wasmkernel-sandbox`, `cargo tree -p <crate> -e normal,build --prefix none --format '{p}'` piped through `grep -E '^(tokio|async-std|smol|futures-executor|wash|wasmcloud)'` must print nothing. It also fails on any `async fn` in `crates/wasmkernel-sandbox/src`.

`wasmkernel-sandbox` and `wasmkernel-wit` have `#![forbid(unsafe_code)]`. The library never panics on a guest, file or network byte, never calls `process::exit` and sets no panic hook.

## Sandbox library rules (SB1 to SB6)

- SB1. No lock is held across a machine call (start, snapshot, exec, spawn, stop) or an embedder callback.
- SB2. Lock order: the `Sandboxes` registry, then an owner's table, then a sandbox's slot.
- SB3. The keeper never calls a blocking machine method. It starts a job thread for that.
- SB4. Embedder code runs in four places only. The egress callback runs on `net-policy` threads, and must not block or do a lookup (rule N1). A `run_with` or `drive` callback runs on the caller's thread, and a slow one only slows that command (its pipe fills and the guest waits). The wakers of a polled `Running` or `OutputStream` run on the keeper thread, on the machine's threads and on the thread of a call that ends the command, and must not block. The `tracing` subscriber runs on every library and machine thread.
- SB5. Every command is in its sandbox's job table from admission to its end. Its guard is held by every handle that can see it.
- SB6. The library sets no panic hook. A panic in the egress callback is caught by the host (N5). A panic in a `run_with` callback unwinds the caller, and the guard kills the command. A panic in a waker or the `tracing` subscriber on the keeper thread is caught and logged, and the keeper goes on.

## The WIT and its copies

`crates/wasmkernel-wit/wit/sandbox.wit` is the source of `wasmkernel:sandbox@0.1.0`. Its copies must not drift:

- `crates/wasmkernel-guest/wit-wasmcloud/sandbox.wit` is the same file with the first line `package wasmcloud:sandbox@0.1.0;`. The test `the_wasmcloud_copy_differs_only_in_the_package_line` in `wasmkernel-wit` fails on any other difference.
- A host that serves the WIT under the wasmcloud name may keep its own copies of it. A change to `sandbox.wit` must reach them in the same step.

`wasmkernel_wit::WIT` holds the text. Its unit test checks the 11 functions of the `sandboxes` interface.

## Parts

The machine crate (`crates/wasmkernel`) is one Cargo package, a library and the binary. All files are MIT (SPDX
header and copyright line). Runtime dependencies: `wasmtime` (default
features off; `cranelift`, `runtime`, `async`, `std`,
`parallel-compilation`, `threads` (the shared memory of an SMP kernel) and
`gc`, which is listed only because wasmtime's `wasm_exceptions` setting
exists only with it; `engine::config()` turns `gc_support` and
`wasm_exceptions` off again, so a module with GC types or exceptions is
refused whatever features wasmtime is built with (a JIT module's bytes come
from guest memory, and a GC collection would suspend a fiber outside
`wasm_switch_to`, R3); the cargo feature `wash-runtime-features` adds the
ones wash-runtime turns on, `addr2line`, `anyhow`, `backtrace`,
`component-model`, `component-model-async`, `demangle`, `gc`, `gc-copying`,
`gc-drc`, `gc-null` and `pooling-allocator`, so that the host's own tests
run as the plugin's build does; the cargo feature `zstd` is the `zstd`
crate for compressed snapshot files, Snapshots below), `libc` (terminal,
signals, `write(2)`, `getentropy` in `entropy.rs`, `SO_LINGER` for a
forward's reset, and on macOS `proc_pidinfo` for `procinfo.rs`, which needs
`proc_taskinfo::default`: 0.2.191 or later), `sha2` (the key of the compile cache, the hashes of the
release's files), `ureq` 3.5 (HTTP disks and the release's downloads,
with a timeout per read; default features off but `rustls`, so without
`gzip` a range body is never decoded), `flate2` (the gzipped data disk
template; the Rust backend), `serde_json` (the release's indexes and
`.kwsnap` files, read into `Value`, no derive), `mio` (`os-poll` and
`net`: the poll loops of the network and channel threads and the host's
sockets, without an async runtime), `tungstenite` (Wisp's WebSocket;
default features off but `handshake`, so it brings no TLS of its own; the
guest WebSocket client takes its key and accept functions) and
`rustls` with `webpki-roots` (`wss://` with the TLS `ureq` already uses,
ring and the bundled Mozilla roots; named at the versions `ureq` brings,
so no second copy is built). No argument parser.

Files below are in `crates/wasmkernel/src/`.

| File | Duty |
| --- | --- |
| `tasks.rs` | One CPU's `Store` and every kernel task as a suspended call on it (Task stacks, below). The only code with `unsafe` that depends on wasmtime internals; its stress test is `tasks/tests.rs` with `tasks/switch.wat`. |
| `machine.rs` | What all CPUs share: the console, the clock, the exit (first exit wins), the log lines; `run()`, the library's entry; the disks in order, the data disk; the boot's choice of kernel and CPU count, and the `--stats` lines. |
| `cpu.rs` | What one CPU owns: its Store, the kernel instance, the JIT state, and its imports in three sets, every CPU (clocks, random, console output, `sched_yield`, `proc_exit`, the task switch, the JIT, the stack dump), SMP (`wasm_init_flag`, `wasm_cpu_count`, `wasm_cpu_start`, `wasm_stack_drop`) and CPU 0 only (console input, the idle wait, the disks, the network, every other device); the native lane's probe (`wasm_driver_wkcpu_init`, which opens the lane on CPU 0) and its `wasmkernel:cpu` imports, which run on the CPU's own `LaneCpu` (Native lane, below); the thread of a CPU other than 0 runs here too. |
| `smp.rs` | The CPUs other than 0 (Many CPUs, below): the CPU count and its lines, `Smp` (start, the interrupt words, the end), the `irq0` watcher thread. |
| `kpatch.rs`, `kpatch/remap.rs` | Node's `js/core/kpatch.ts` and `kremap.ts`: the bundle's patch from the UP kernel to the SMP kernel (KWP1 and the code remap), both SHA-256 hashes checked. |
| `load.rs` | The kernel file: the bundle sections (`unkernel.initrd`, `unkernel.cmdline`, `unkernel.datadisk`; `unkernel.kernel.smp.kwpatch` is `kpatch.rs`'s), the type of `env.memory`, whether the kernel is SMP, its memory shared and whether it imports the lane's probe (`kernel_kind`'s `smp`, `shared` and `lane`), the lane's data section (`data_holds`), the initrd fit check. |
| `engine.rs` | The wasmtime settings (no native unwind info: on macOS it cost every run about 150 ms at exit) and the compile cache of the kernel: its name hashed once per process for each kernel file, and `precompile`'s file (0644 in 0755 folders) for other uids to read. |
| `mem.rs` | The bounds-checked view of guest memory that every import uses: a raw base and length over a plain or a shared memory (`Ram`), with atomic access to interrupt words. Its `unsafe` is the raw view and `AtomicU32::from_ptr`, each with a `// SAFETY:` line. |
| `wasi.rs` | The WASI preview 1 subset: fd 0 to 2, a preopened `/` holding `initrd`, clocks, random, `poll_oneoff`. |
| `console.rs` | Input queue, window size, stop and sync requests between threads; the output sink. |
| `devices.rs` | The "not present" answer of every device import but those of the disks, the network and vsock, and a trapping stub for an import the host does not know. |
| `block.rs` | kwblk: `wasm_driver_block_info`, `_submit` and `_reap`, the request checks, the pending requests, the counters of `--stats`. |
| `disk.rs` | The `Disk` interface, `Completions` (the answers that come later, from any thread), file disks with their `.kwsnap`, the in-memory overlay. |
| `http.rs` | Disks read over HTTP with range requests: the chunk store, the fetch threads, read-ahead, the distro header's prefetch and warm set. |
| `kwsparse.rs` | The data disk template (kwsparse, gzipped or not) and the sparse image file made from it. |
| `images.rs` | Distro images: the file system and label in an image's head, the distro header, a checkout's images, and whether a NAME and the default kernel come from the checkout or the release. |
| `release.rs` | The release a run uses, its indexes, and the downloads into the cache shared with `js/cli.ts`. |
| `jit.rs` | `kw_host_jit_caps`, `kw_host_jit_compile`, `kw_host_jit_free`, the budget and the request for a JIT reset; the FMA probe, the `KW_JIT_*` variables (`JitTuning`) and the cost answer of a compile. |
| `snapshot.rs`, `snapshot/file.rs` | Snapshots (below): `Snapshot`, its `KWSNAP1` file (encode, decode with bounds checks, write through a temporary file), `MemImage`, `SnapshotOptions` and `SnapshotError`, and the restore's checks (CPU count, disks, devices). |
| `cycle.rs` | The park cycle on CPU 0: the request, `wasm_snapshot_point`, discard mode, commit and hold on the `snapshot-commit` thread, and the JIT reset's point and back-off. |
| `clock.rs` | `MachineClock`: the one monotonic clock of the machine, with the offset a restore sets and a hold advances. |
| `net.rs` | kwnet: the four `wasm_driver_net_*` imports, the send and receive queues between the CPU thread and the network thread, bit 2, the counters of `--stats`. |
| `netpolicy.rs` | The policy: the one check before every host connect, new UDP flow and DNS answer, its caps, the open and closed presets. |
| `netstack.rs` | The stack (Node's `js/core/net.ts` without its tunnel): ARP, DHCP, DNS, ICMP echo, UDP flows, and TCP in `netstack/tcp.rs`. No I/O (no sockets, threads or clock reads), so tests drive it with frames; its fuzz test is `netstack/random.rs`. |
| `netloop.rs` | The network thread: a `mio` loop that owns the stack and the backend, its timers, start and stop. |
| `netdirect.rs` | The direct backend (Node's `js/node/net.ts`): the host's TCP and UDP sockets, and `getaddrinfo` on a pool of 4 threads, or the resolver an embedder set once per process with `set_resolver`. |
| `netwisp.rs` | The Wisp v1 backend (Node's `js/core/net-wisp.ts`): one WebSocket on a thread of its own, the fake addresses of names. |
| `loopthread.rs` | The thread of a `mio` loop (the network's, the channel's) and its one stop: a flag, a wake, a wait of up to 2 s. |
| `netroutes.rs` | `fetchRoutes` (Node's `js/core/net-fetch.ts`): the routes, names the host answers on port 80 with a base URL or a Rust closure, as a wrapper around the backend (Network wrappers, below). |
| `netsni.rs` | `policyBackend` (Node's `js/core/net-policy.ts`): the name policy, which sniffs the SNI or Host of a guest connection and asks a closure before it leaves; `sniff_tls` and `sniff_http` are public pure functions. |
| `vsock.rs` | kwvsock: the answers of the five `wasm_driver_vsock_*` imports, the two packet queues between the CPU thread and the channel thread, bit 6, the counters of `--stats`; `Vsock`, the device's options. |
| `vsockhost.rs` | The host end of the vsock protocol (Node's `js/core/vsock.ts`): packets, connections, credit, shutdown, reset, listeners, the connection caps. No I/O (no sockets, threads or clock reads), so tests drive it with packets; its fuzz test is in the file. |
| `chanloop.rs` | The channel thread: a `mio` loop that owns the vsock end, the kwtty sessions, the forwards' sockets and the timers, and takes the API's requests. |
| `stream.rs` | What every handle is made of: a bounded byte pipe and a one-shot result, each with a blocking front, a `try_` front that never blocks and a poll front (`poll_front`: look, else arm the one wake slot and look once more). |
| `tty.rs` | kwtty (Node's `js/core/tty.ts`): frames, OPEN's options, start failures, and the client's session on pipes, on a pty, as CONNECT and as ATTACH, with exec's kill. No I/O. |
| `forward.rs` | Port forwards: TCP listeners and their connections on the channel loop, each joined to a CONNECT session. |
| `fs.rs` | The interface of a file system the guest mounts: `Fs`, `FsFile`, `FileCaps`, `Errno`, `FsError` and the attribute shapes. No I/O. |
| `memfs.rs` | `MemFs`, Node's `MemoryFs`: a tree in memory with a host API and change listeners. |
| `p9.rs` | The 9P2000.L codec and `P9Server` (Node's `js/core/9p.ts`): a pure state machine that parses requests, plans them, hands out `Job`s and commits their results. No I/O, no thread, no clock read on the channel thread. |
| `fswork.rs` | A mount's threads: `Pool` (the workers that run a backend's calls), `Results` (their sink, which wakes the channel loop) and `Closer` (the thread that drops released files and file systems). |
| `hostdir.rs` | `HostDir`, a host folder as an `Fs` (Node's `nodefs.ts`); the only code that names host paths and the only 9p code with `unsafe`. |
| `mounts.rs` | Mounting: `MountSpec`, `Mount`, the errors, and the table that serves a file system on 9p and has the guest mount it through exec. |
| `p9test.rs` | For tests: a guest 9P2000.L client and a rig that runs a server with its jobs inline or held. |
| `shm.rs` | kwshm (Node's `js/core/shm.ts`): the five `wasm_driver_shm_*` imports on the CPU thread, the request and copy-job queue, the exports with their serials, bit 7, and the handles `ShmFile` and `ShmError`; `Shm`, the device's options. |
| `vsockapi.rs` | The raw vsock API (Node's `vm.vsock`): `VsockListener` and `VsockStream` as blocking handles, and the loop's end of them (listeners, raw connections, pumps). |
| `commands.rs` | Host commands (Node's `js/core/commands.ts`): kwcmd's frames on port 1020, one handler per guest process on a thread of its own, the table of names and its syncs. |
| `guestrun.rs` | Programs the host runs in the guest as root with one deadline over the whole run (Node's `guestRun`); the mount table and the command table own one each. |
| `wasiprog.rs` | One WASI program (preview 1 and 0): the imports, the link to kwwasi, the clocks and errnos, the program Engine (Node's `wasi-program.ts`). |
| `wasiexec.rs` | The WASI server on vsock port 1021: connections, the module cache and identities, a thread per program, the kill and the reaper; `WasiOptions`, `WasiServer`, `WasiStats` (Node's `wasi-exec.ts`). |
| `fetch.rs` | `fetch_over`: one HTTP/1.1 request over a stream to a guest TCP port, the body read as the caller reads (Node's `fetchOver`, `js/core/http.ts`). |
| `ws.rs` | The guest WebSocket client (Node's `websocketOver`, `js/core/ws.ts`): `GuestWebSocket` over `Machine::connect`, with its own frame codec (Guest channel, below). |
| `limits.rs` | `ChannelLimits`, the guest channel's bounds, with its open and closed presets. |
| `api.rs` | `Machine`, a machine on a thread of its own (the library's other entry, beside `run()`), and its handles: `Command`, `Process`, `Pty`, `GuestStream`, `Forward`, `CancelToken`. |
| `ficlone.rs` | Linux only: `ficlone`, a copy-on-write clone of a whole file (`ioctl(FICLONE)`, XFS and Btrfs); false where the file system cannot. Its one `unsafe`, with a `// SAFETY:` line. |
| `procinfo.rs` | `process_thread_count()` and `process_rss_bytes()`, for an embedder that checks a machine for leaks: `Threads:` and `VmRSS:` of `/proc/self/status` on Linux, `proc_pidinfo(PROC_PIDTASKINFO)` on macOS (its one `unsafe`, with a `// SAFETY:` line), `None` elsewhere. |
| `cli.rs`, `main.rs` | Flags, the `--input` script, usage text; the terminal, signals, timeout, `{sync}` and exit. Only `main.rs` exits the process. |
| `entropy.rs` | The host's random bytes (`getentropy`): session and disk ids, TCP sequence seeds, WebSocket masks, WASI `random_get`, a restored host's first port. |
| `tmpfile.rs` | Temporary files: a name of their own per attempt, a `flock` while they are written, and the removal of the leftovers that nobody holds. |
| `testdir.rs`, `testhttp.rs` | For tests: temporary folders, and an HTTP server on 127.0.0.1 with range requests and faults. |
| `nettest.rs`, `testwisp.rs` | For tests: guest frames, a fake backend and harnesses for the stack, a backend alone and a whole network loop; a Wisp server on 127.0.0.1, also over TLS, with a certificate that only test builds trust. |
| `shmtest.rs`, `cmdtest.rs`, `wasitest.rs` | For tests: a kernel's kwshm driver on a thread with a test memory; kwcmd's side of one run; kwwasi's side of one program and small wat programs. |
| `vsocktest.rs`, `ttytest.rs` | For tests: a guest end of vsock that keeps Linux's counters, and a rig for the channel loop; kwtty's frames built by hand, a fake kwtty, and a `Machine` whose guest is that fake. |
| `lanetest.rs` | The native lane's machine tests: the off reasons and their lines, the refusals before the boot, the probe on another CPU, the stats line; on arm64 macOS (`hvf`) set R's kwtest on the lane, the counters of a real run and a second machine while one holds the VM, the agreement tests (kwtest and abitest on both engines) and the wall tests, with the guests of `tests/lane-guests/`; `lanetest/hvf/snapshots.rs` (saves and restores across engines, JIT resets, Node's restore of a lane save) and `lanetest/hvf/vdso.rs` (the vDSO's clocks on both engines and across engine changes). |

The shape is per CPU: one Store, kernel instance, `Tasks` and thread per
CPU, with a per-CPU task map, JIT and counters, over one guest memory, one
machine clock and one console. `--cpus N` adds threads to it (Many CPUs,
below).

## Task stacks (`tasks.rs`)

The kernel switches tasks through `unkernel.wasm_switch_to(prev, next,
is_new, prev_dead)`. Each task is a `call_async` future (`_start`, or
`ret_from_fork(prev, next)` for a new one) on the one Store, polled by
hand with a no-op waker. The import records the request in the Store's
data and returns `Pending` once; the driver parks the current future under
`prev` (or drops it when `prev_dead`), then starts or resumes `next`.

wasmtime's public API lets only one call hold a Store; this module keeps
many suspended at once. Each future holds a `&mut Store`, which Rust's
aliasing rules do not allow on paper. It is sound only under these rules,
which the module documents and enforces where it can:

- R1. One `Tasks` lives on one OS thread for its whole life (not `Send`).
- R2. Exactly one task future is polled at a time; a parked one never is.
- R3. A task suspends only inside `wasm_switch_to`. Any other `Pending` is
  a host bug and ends the machine with 255, so every other import returns
  without suspending: `poll_oneoff` blocks the thread.
- R4. Between two polls the driver may use the Store; no reference it
  makes there outlives that use.
- R5. All task futures are dropped before the Store (`Drop` orders it).
- R6. No task future is leaked.
- R7. wasmtime is pinned exactly (`=48.0.10` in `Cargo.toml`). An upgrade,
  also to another 48 patch, needs a green stress test and a new reading
  of wasmtime's `fiber.rs` (and of the other places the module
  documentation lists, with line numbers for 48.0.10), with and without
  the `wash-runtime-features` feature, which turns on wasmtime's `gc` and
  component model as wash-runtime builds it. The reading of 48.0.8 to
  48.0.10 found `fiber.rs`, `func.rs`, `linker.rs` and
  `vm/traphandlers.rs` byte-equal; the changes (a store-local subtype cache,
  the threads check in `config.rs`, a cap on a memory that may not move)
  touch no fiber state. With `gc` built in, a LIFO root scope is
  `lifo_roots.len()`; only host GC values (`Rooted::new`) and a collection
  push roots, and the host and the kernel hold none (funcref tables only),
  so every scope is 0 and a parked task's open scope truncates nothing. The
  features change the compile cache key once (`precompile_compatibility_hash`
  covers features and tunables), so a build with the feature keeps its own
  compiled files. Because a GC collection would yield from a libcall, the
  engine turns `gc_support` and `wasm_exceptions` off (Parts): a kernel or
  JIT module with a GC type or an exception does not validate
  (`the_engine_refuses_a_gc_type`, `the_engine_refuses_exceptions`).

The stress test (`cargo test --lib tasks::`, debug and release) needs no
kernel: 100,000 switches over more than 10,000 tasks with random stack
depths, and tasks that die or restart on a fresh stack. The other tests
of the module add a trap deep in a task, a stack overflow, a panic in an
import and module instantiation while tasks are parked. They count live
fiber stacks, so a leaked stack fails them.

## Many CPUs (`smp.rs`, `cpu.rs`, `kpatch.rs`)

`--cpus N` (`Options.cpus`, default 0, which is not given: 1 at a boot, the
snapshot's count at a restore; `Machine::cpus()` is the number the
machine runs on) runs the SMP kernel on N CPUs, as `js/cli.ts --cpus N`
does: one kernel instance per CPU on its own thread over one shared
memory. The CLI takes 1 to 32 and the machine caps at `MAX_CPUS`, 16 (the
kernel's NR_CPUS).

- **Which kernel and how many CPUs.** The count is worked out before the
  engine, from the kernel's bytes (`load::kernel_kind`). With `cpus` above
  1 and a kernel that is not SMP but carries `unkernel.kernel.smp.kwpatch`,
  the host derives the SMP kernel itself (`kpatch.rs`; any `--kernel FILE`
  bundle, the checkout's and the release's alike) and logs
  `[host] SMP kernel from the bundle's patch (N ms)`. A kernel that is not
  SMP runs on one CPU with `[host] this kernel is not SMP: N CPUs asked, it
  runs on one`; one whose memory is not shared with
  `[host] this kernel's memory is not shared: N CPUs asked, it runs on
  one`; more than 16 runs on 16 with `[host] N CPUs asked: the SMP kernel
  runs on at most 16`; `cpus` 0 is 1. The checkout's bundle (c17c6b7) has no
  patch, so `--cpus 2` with it runs on one CPU with the first line; the
  SMP rows of the tests use a release bundle that has one. The release's
  separate `unkernel-smp.wasm` is not used.
- **The memory.** An SMP kernel imports a shared memory. The machine makes
  one `SharedMemory` (initial = maximum = `--mem` MiB) before CPU 0's Store
  and defines it as `env.memory` in every CPU's linker, so more CPUs add
  Stores, task stacks and JIT code, not guest RAM. `Config::shared_memory`
  is always on: it is not part of wasmtime's compile hash, so the kernel
  cache key is unchanged. The host's view of memory (`GuestMem`) is a raw
  base and length, not a `&mut [u8]` over memory another CPU writes; the
  slices an import works on are the ranges the kernel hands it, as a DMA
  buffer is handed to a device. Words that CPUs share are read and
  written with atomics (`load_u32`, `or_u32`, `and_u32`; 4-aligned, else a
  fault).
- **Threads.** CPU 0 stays on the machine's thread with every device. Each
  other CPU is a thread `cpu-N` that builds its own linker, Store, instance
  and `Tasks` and drops them there. `wasm_cpu_start(cpu, idle)` on CPU 0
  returns -38 (ENOSYS) for `cpu` below 1 or not below the count, in discard
  mode (Snapshots, below), for a CPU
  started before (`[host] cannot start CPU N: it was started before`), once
  the machine is ending, has its exit or was asked to stop (Node's
  `startCpu`), and when a thread cannot be spawned (`[host] cannot start
  CPU N: ERR`); else it spawns the thread and returns 0 at once. A CPU
  counts as started only once its thread is spawned. The
  thread checks that the data-segment flag reads 2 (else the fatal
  `the data-segment flag at X is not 2: a new instance would initialise
  the memory again`), instantiates, takes `kw_secondary_entry` (else the
  fatal `this kernel has no kw_secondary_entry export`) and runs its tasks
  from there. A secondary's entry or `ret_from_fork` that returns is Node's
  trap, exit 254 `[host] wasm trap: CPU N: kw_secondary_resume returned` (at a
  restore; `kw_secondary_entry returned` at a boot). On CPU 0 it is a
  fatal (255) with Node's `kw_resume returned`, `_start returned` or `task
  returned from ret_from_fork`. A restore starts the other CPUs at
  `kw_secondary_resume` (`Smp::new` with `resume`). An SMP kernel on one CPU gets the shared memory and the SMP
  imports and no other thread.
- **Imports.** Every CPU has the every-CPU set and the SMP set (`wasm_cpu_start`
  answers -38 on a CPU other than 0). A CPU other than 0 gets a fatal
  stub for every other import of the module: `[host] fatal: CPU N: the
  kernel called M.NAME, which only CPU 0's host serves`, exit 255. Device
  state lives in CPU 0's Store only, and so do the device interrupt bits
  (1, 2, 3, 4, 6, 7), which CPU 0's thread raises after `poll_oneoff` and in
  its clock hooks. A trap on another CPU is `[host] wasm trap: CPU N: ...`
  (exit 254).
- **Interrupt words.** CPU 0's word is `wasm_host_irqs`; the others' are
  read once from `kw_prof` when the CPU starts (version 2 at +0,
  `irq_word[cpu]` at +56, 4 bytes each, inside memory and 4-aligned). A
  kernel without them still starts the CPU, with `[host] this kernel's
  kw_prof has no interrupt words: the end may wait for CPU N`; the end then
  cannot notify that CPU. The kernel sends IPIs itself (an `atomic_or` and a
  notify of the word); the bits are 24 reschedule, 25 call-function, 26
  stop and 27 kick.
- **CPU 0's idle.** The other CPUs wait in wasm, so a notify wakes them;
  CPU 0 waits in `poll_oneoff` on a Condvar, which a notify cannot end. The
  `irq0` thread (started with the first other CPU) waits on CPU 0's word in
  each idle period of CPU 0 and ends the period when the word is raised;
  `poll_oneoff` also checks the word before it waits, so no wake is lost. A
  spurious wake ends one idle wait with no events, which the kernel takes as
  a normal wake. It is used only while another CPU runs. The `irq0` thread
  never spins: it costs one loop per idle entry.
- **Shootdowns and the JIT.** TLB and icache shootdowns are the kernel's
  `smp_call_function_many` with wait, which works once IPIs reach every
  CPU; the host's part is that `wasm_cpu_start` answers 0 only for a CPU
  that will run. Each CPU has a `JitHost` on its own table and the machine's
  memory; with a shared memory the caps add bit 3 (8, `CAP_SHARED`) and
  kwemu's modules import the shared memory. The module budget is one count for
  the machine (JIT, below).
- **The end.** Stop points are as on CPU 0 (`poll_oneoff`, `sched_yield`,
  `wasm_switch_to`), and on every other CPU also `clock_time_get`, which the
  kernel reads between waits. A stop check there reads two flags with no
  lock: that the machine is ending, and that a stop was requested. When
  CPU 0's run returns, the machine sets the flag and, every 1 ms for at
  most 2 s, notifies each started CPU's word and sets bit 27 (kick) in it,
  because a bare notify does not end the idle wait of a CPU with no timer
  armed; a CPU still running after that is logged `[host] CPU N did not stop
  within 2 s; left running`, its thread is left, and
  `Machine::cpus_left_running` counts it. Then `irq0` is closed
  (close and notify CPU 0's word, 100 ms more; `[host] the interrupt
  watcher did not stop; left running` if it does not end). When another CPU
  ends first (its `proc_exit`, a trap, a fatal), it records the exit (the
  first wins), stops the machine and ORs bit 26 (stop) into CPU 0's word
  with a notify, which wakes every waiter of that word, `irq0` among them,
  and which CPU 0 takes even while it spins with interrupts off.
- **After a guest panic** (exit 253) the other CPUs end like any other
  machine's: the kernel's stop IPI handler (`kw_ipi_stop`, with the D7 fix
  in set Q, kernel `d972500+d7.1`) yields to the host, so a CPU reaches a
  stop point and the end of 2 s above finds it. The guest-panic tests
  (`crates/wasmkernel/tests/guest_panic.rs`, `crates/wasmkernel/tests/guest_panics_repeated.rs`) check the
  thread count back at its baseline after each of 20 panics at 4 CPUs and
  the RSS growing by less than the guest memory. Without the fix (every
  upstream build; ours from `17d2448+d7.1`, set N), the other CPUs are
  parked in the kernel's
  `wait32` on a private address that no import touches and no notify on a
  known address reaches, and wasmtime cannot end a thread parked in a wasm
  wait on an address the host does not know (no epoch, unpark or Store drop
  wakes it). They are left parked until the process ends: the end waits the
  same 2 s and logs `[host] CPU N did not stop within 2 s; left running`
  for each. The CLI exits, so it does not matter there; a program that
  embeds `Machine` leaks N-1 threads and one guest memory for each machine
  that panicked.
- **A Rust panic on a CPU's thread** (a host bug, not a guest trap) ends the
  machine. A secondary's thread body runs inside `catch_unwind`: the panic
  is that CPU's fatal, `[host] fatal: CPU N: host panic: TEXT` with exit
  255 (the first exit wins), then the stop and the stop IPI on CPU 0's
  word, and the CPU's Store is dropped on its own thread (T1). CPU 0's run
  is inside `catch_unwind` too, and its panic becomes the same fatal
  (`CPU 0: host panic: TEXT`), so the normal end runs after it and stops
  and joins the other CPUs. The same `fatal` serves a JIT reset that cannot
  go on. Rust's panic hook still prints its line on stderr. A panic on the
  machine's thread outside CPU 0's run (the boot, a reset, the end) is
  caught around the whole run: `[host] fatal: host panic: TEXT`, exit 255,
  then the end as for any exit (the channel and shm close, the Control
  stops, a queued snapshot fails).
- **Thread rules** (the guest channel's six, for many CPUs):
  - T1. Each CPU's Store, instance, `Tasks` and linker are made, used and
    dropped on that CPU's thread.
  - L1. Each vCPU is created, run and destroyed on one thread: a CPU's vCPU on its CPU thread, a ring vCPU on its ring thread.
  - T2. Only CPU threads read or write guest memory (and the bytes of an
    interrupt word), inside their imports or right after their run returns.
    The `irq0` thread and the end wait on and notify words through
    `SharedMemory`; the end also sets the kick bit (T3).
  - T3. The host's writes to an interrupt word are atomic and touch only the
    host's bits: it ORs the device bits 1, 2, 3, 4, 6 and 7 and clears only
    bit 4 (sync). Bits 24 to 31 it writes only at the end of the machine:
    bit 26 on CPU 0's word when another CPU's thread ends, and bit 27 on the
    other CPUs' words in the end's loop. Both are followed by a notify. The
    kick has no handler in the kernel; the kernel itself raises it as a
    plain wake. Unknown bits are never written.
  - T4. Device state lives in CPU 0's Store only; a CPU-0 import called on
    another CPU ends the machine (255).
  - T5. Every thread the machine starts is joined before `run_machine`
    returns, except a CPU that did not stop within its bound, which is
    logged and left, and the `snapshot-commit` and `snapshot-drop`
    threads, which run user closures (Snapshots, S5).
  - T6. Every wait has a bound or a waker the end uses: the other CPUs'
    wasm waits (the end's notifies), `irq0` (close and notify), the joins
    (2 s).
  The guest channel's rule that only the CPU thread touches guest memory now
  reads: only CPU 0's thread, for device memory work (shm copies, block,
  network, vsock). The task stacks' rules R1 to R7 hold on each CPU.
- **Task drops.** `wasm_stack_drop(task)` records the id on that CPU's
  switch state; the driver drops the parked future between polls, before
  it parks `prev`, never inside another task's poll (R2). The kernel calls
  it from idle too, so an idle CPU frees its moved stacks at its next task
  switch. At most 4,096 ids wait for one switch; a later one is let go, and
  its stack stays until its task starts afresh on that CPU or the CPU's
  Store ends, as the kernel does when its own list of 32 is full (it
  counts those as `lost`). The first let-go of a Store logs `[host] CPU N:
  more than 4096 stack drops before one switch; the others keep their
  stacks until their tasks start afresh`.
- **Patches.** `kpatch.rs` applies KWP1 and the code remap as `kpatch.ts`
  and `kremap.ts` do, walking the patch as Node does (the difference runs
  read across the controls, the extra bytes checked first) with Node's four
  error texts (`kernel patch: ...`); it never panics on a patch byte. The
  stricter checks this host already had stay before any allocation (the
  controls' sum against the target's length, a target over 4 GiB, a LEB128
  past 64 bits). Tests also run Node's own hash-less vectors through a
  private `apply(base, patch, verify)`; `apply_kernel_patch` always verifies.
- **The late bring-up (upstream's change).** Upstream's kernel now brings
  the other CPUs up late, after init's first idle, and kwparkd brings every
  CPU up before a park. The host needed no change: `Smp::start` has no
  timing assumption, `wasm_cpu_start` from a work item on CPU 0 is an
  ordinary import call, so snapshots and JIT resets see every CPU, and the
  host's kwtty connect retries every 100 ms for 30 s. A real SMP test that
  boots at `rdinit` or uses the console before kwtty answered appends
  `kw.smp=boot` (`SMP_BOOT`, before the ` -- ` that starts init's words;
  older kernels ignore it); two tests keep the late path covered
  (`every_cpu_is_online_by_the_first_exec`,
  `a_snapshot_right_after_boot_sees_every_cpu`).
- **Upstream's a4246fb is not ported.** It prestarts the CPU workers, which
  saves about 100 ms at 4 CPUs in Node because a V8 worker and its module
  instantiation are slow to start. Here a CPU is a native thread, and
  instantiating a compiled module costs milliseconds; the later CPUs
  already come up after init's first idle, off the boot's path. Prestarted
  threads would hold Stores for CPUs the kernel may never start, and every
  JIT reset would have to end them too (S1). To revisit if the SMP cold
  start shows in the end-of-program measurement.
- **Stats.** `--stats` prints CPU 0's counters line, `[host] jit:` as the sum
  of all CPUs (the fields this host's `JitStats` has; `max_live` summed as
  Node's key list does, `max_compile` the largest) and, with more than one
  CPU, `[host] jit cpuN:` for each. Each other CPU's per-compile JIT lines
  start with `CPU N: `, as Node's.
- **No host-memory check** for many CPUs (Node has none). The 16-CPU runs
  use `--mem 2048`, as Node's `--firefox` case does with 4.

- **Task cap.** `Options::max_tasks` (`None`: no cap) bounds the guest task stacks the CPUs hold at once. Each task holds a fiber stack and its guard, 2.4 to 2.8 mappings measured, so an uncapped fork bomb could pass an embedder's share of `vm.max_map_count`. A new task past the cap ends that machine alone with exit 255 and the reason `the guest has more than N tasks (max_tasks)`. The sandbox library sets 512 by default, sets the guest's `kernel.threads-max` 32 below it so that a fork bomb stops at an `EAGAIN` before the host cap, and counts 3 mappings per task in the map budget of `wasmkernel_sandbox::maps::sandbox_budget`.

## Loading, imports, exit

- **ASLR.** New bundles boot with the guest's address-space layout
  randomisation off (upstream's choice: kwemu reuses compiled code across
  processes). `Options.aslr` (default false, as Node's; the CLI's `--aslr`)
  appends ` kw.aslr=1` after ` kw.user=NAME` whatever gave the base command
  line (`--append`, the bundle's, the default). An embedder that runs
  tenants' guests in one machine should decide on it: with it off, every
  guest process has predictable addresses. A restore ignores it with the
  rest of the command line, and a bundle older than 8a09fc1 ignores
  `kw.aslr=1`.
- **Swap.** `Options.swap` (`Swap::Zram(Option<u64>)` or `Swap::Zswap(..)`,
  default `None`; the CLI's `--zram[=MiB]` and `--zswap[=MiB]`) appends
  ` kw.zram=50%` or ` kw.zram=N`, or ` zswap.enabled=1 kw.swapfile=100%`
  or ` zswap.enabled=1 kw.swapfile=N`, after ` kw.user=NAME` and before ` kw.aslr=1`. One
  field, so the library cannot ask for both (Node's SDK throws then).
  Zswap's file lives on the data disk, so it needs `--data`. A restore
  ignores it.
- The memory is created with initial = maximum = `--mem` MiB (default
  512) and never grows. A 32-bit `env.memory` is accepted, plain for the UP
  kernel and shared for the SMP kernel (Many CPUs, above); `vmlinux` (a
  64-bit memory) is refused with one line and exit 1.
- The compiled kernel is kept in `$XDG_CACHE_HOME/wasmkernel`
  (else `~/Library/Caches/wasmkernel` on macOS,
  `~/.cache/wasmkernel` elsewhere; made with mode 0700 on the
  first boot that uses it), keyed by the kernel file's SHA-256 and
  wasmtime's compatibility hash, in files of mode 0600. A directory that
  is a symlink, neither ours nor root's, or writable by the group or
  others is not used, with one log line; a cache file that is not a
  regular file of ours or root's, or that the group or others can write,
  gets one log line too, and is compiled again and replaced.
  Old files are never removed: each kernel build (and each wasmtime
  version or setting) leaves one of about 22 MB (21.7 MB for the bundle
  of upstream 75694e2, 2026-11-25). Deleting the directory is safe; the
  next start compiles again. wasmtime's own `cache` feature is not used:
  it would also store every JIT module.
- Every import the kernel declares and the host does not know gets a
  function that traps when called, and one line at start:
  `[host] unknown import unkernel.NAME: it traps when called`. A newer
  kernel with a new optional import still boots, and the gap shows on the
  first run. A call of such an import is a wasm trap (exit 254).
- Exit codes are those of `js/cli.ts` (testing.md), plus 129, 130, 131
  and 143 for SIGHUP, SIGINT, SIGQUIT and SIGTERM. A broken rule of the
  host found inside an import exits 255. A refused flag exits 255 with one line;
  every flag of `js/cli.ts` the host lacks is refused by name; `--cpus N`
  is a flag of the host (1 to 32, digits only).
- A stop (timeout, signal, Ctrl-]) is seen in `poll_oneoff`, `sched_yield`
  and `wasm_switch_to`, the stop points (and in `clock_time_get` on a CPU
  other than 0). A kernel that reaches none of
  them within 2 s is ended by the CLI with the same code; that exit does
  not print `--stats`.
- The host's lines go to stderr when they happen: the panic text at the
  panic, a trap's backtrace when the CPU stops, and the JIT's lines (the
  budget line, failures) at the next `sched_yield` or `poll_oneoff`,
  since the JIT's imports cannot reach the log.

## Native lane (`cpu.rs`, `machine.rs`, `lanetest.rs`)

`--cpu-engine kwemu|auto|native` (`Options::cpu_engine`, the sandbox's
`Config::cpu_engine`) picks what runs the guest's user code; the wasm
kernel keeps every decision. `kwemu` is the default and never touches the
hypervisor. `auto` and `native` need a set R kernel (it imports
`unkernel.wasm_driver_wkcpu_init` and `wasmkernel:cpu`) with a shared
memory, so a 1-CPU machine boots the SMP kernel (from the bundle's patch).
A restore takes the kernel its snapshot names: when the snapshot's
fingerprint (the kernel's banner) is not in the file's data section, the
bundle's SMP kernel is derived, so a 1-CPU `auto` or `native` machine's
save restores from the same bundle on any engine. Node's CLI picks the UP
kernel for one CPU and refuses such a save; it restores it with `--kernel
smp.wasm`.

- The probe on CPU 0 opens the process's one VM (`Lane::open`). `auto`
  logs `[host] native lane: off (WHY); kwemu runs user code` and goes on;
  `native` ends the machine with `native lane: WHY`, exit 1. Refused
  before the boot, in this order: a host with no lane backend (all but
  arm64 macOS, `Lane::no_backend`) and a kernel file without the probe
  (both before any SMP kernel is derived for the lane), a memory that is
  not shared, and a `kw.isa=` with `armv8` or `-feat` (the kernel would
  keep user code on kwemu).
  On: `[host] native lane: on (Hypervisor.framework, N CPU[s])`.
- One machine at a time holds the VM; a second one is off with "another
  machine in this process holds the macOS VM". A machine lets the VM go
  before its exit is told, so the next machine can open it.
- Each CPU thread makes its `LaneCpu` at its first `wasmkernel:cpu` call
  (L1); a call with the lane off is a fatal, exit 255. `run` is a stop
  point. An IPI kicks the target vCPU.
- Snapshots do not change: the VM, the vCPUs and the shadows are never
  saved, and every CPU is out of `run` at the point. A restore's
  `kw_resume` probes again on CPU 0, so it takes the engine of the machine
  it lands on: a lane save restores on kwemu and in Node, and a kwemu or
  Node save of the SMP kernel on the lane (a UP kernel's memory is not
  shared, so its saves stay on kwemu). `reset` drops the CPU's whole
  `LaneCpu` (its claim, engine state and vCPU), made again at its next
  call. The vtimer offset changes only at a time map made while no vCPU
  of the lane lives: it puts the counter on the machine clock, and within
  one machine (its JIT resets, `reset`'s drops) never moves it back; a
  restore opens a new lane, whose counter starts from the restored
  clock. A JIT reset keeps the machine's VM: once every CPU of the old
  core has dropped its `LaneCpu`, `Lane::remap` maps the new memory in
  place of the old (it refuses while a `LaneCpu` exists), and the
  re-probe takes the lane again. A sandbox fork is a restore into a new
  machine, so it runs on kwemu while its parent holds the VM.
- Known limit: after a hold's `catch_up`, for up to one kernel tick, a
  vDSO MONOTONIC read can be behind a system-call read by the catch-up
  amount.
- `--lane-check` (needs `auto` or `native`) compares the shadow tables
  with the kernel's page tables at every entry and checks each new leaf a
  fill writes against its PTE; `--stats` adds `[host] lane: exits N
  (...), fills N, batch-filled N, re-levels N, ...`, with the check's counts when on.
- Polled rings (`--lane-rings auto|off|on`, needs `auto` or `native`;
  `Options::lane_rings`). A CPU in ring mode has a second vCPU on its own
  ring thread (L1), made at its first switch and kept; the stub posts each
  synchronous event in the data page's state word and spins up to 200 µs
  for the answer, which the CPU's thread gives inside `run`; a post with no
  answer by then is withdrawn and answered in exit mode, and the ring
  thread parks. Exits only (`off`) is the default: over nine real jobs at 2
  CPUs, `auto` took 4.3% less time and 38% more CPU. `auto` switches a CPU on at 64 events in 1 ms of guest
  time and off after a slice with fewer than 4 events or 200 µs between an
  event and the next `run`, for at most max(1, host CPUs / 2 - 1) CPUs of
  the machine at once; `off` keeps exits (the default); `on` keeps every CPU on rings,
  its ring thread polling between hands instead of parking (a host core
  per CPU, for tests and measurements).
  `--stats` adds `ring on N, ring off N, ring events N, exit events N,
  withdrawn N, ring thread T s` to the lane line.
- Signing: Hypervisor.framework needs the `com.apple.security.hypervisor`
  entitlement. A plain `cargo build` binary gets "no hypervisor
  entitlement"; sign it with `scripts/macos-sign-run.sh` (the cargo runner
  does this for tests) or `codesign --entitlements
  scripts/hypervisor.entitlements -s - -f BIN`.
- `lanetest.rs` holds the lane's machine tests; they take one process-wide
  lock, since a process has one VM. Its `hvf` tests boot set R's
  `smp.wasm` from `UNKERNEL_TEST_SMP_KERNEL`, and its snapshot tests
  (`lanetest/hvf/snapshots.rs`) and the vDSO tests (`lanetest/hvf/vdso.rs`)
  the bundle from `UNKERNEL_TEST_KERNEL`;
  with a set Q kernel there they print
  `skipped: ... has no lane support`, the one skip the check allows for
  them, since set Q has no lane (set R, the pinned set, has one).

## Wall proof (`proofs/wall/`)

The native lane's isolation wall is modelled in Lean 4 in `proofs/wall/`, a
Lake project with no dependencies (no Mathlib). The model writes case files
into `proofs/wall/vectors/`; they are committed, so the Rust tests that
replay them need no Lean.

- Install: `brew install elan-init`. The first `lake` command in
  `proofs/wall/` downloads the toolchain pinned in `lean-toolchain` into
  `~/.elan`.
- From `proofs/wall/`: `lake build` checks the model and its proofs and
  builds the writer; `lake exe wall-vectors` rewrites every file in
  `vectors/`; `lake exe wall-vectors --check` regenerates them in memory
  and exits 1, naming the first file and line that differ;
  `lake exe wall-vectors --dump <file> <case-id>` prints the full state of
  one case. The file formats and case ids are in `vectors/README.md`.
- A change to the model regenerates the vectors and commits them with it.
- `lake build` also builds `WallTest`: it pins each main theorem's
  `#print axioms` output and the descriptor constants the proofs are
  stated with, so a new axiom (a `sorry` among them) fails the build.
- The Rust side is the tests named `wall_`, which read the files with
  `include_str!`. Those in `crates/wasmkernel-lane/src/wall.rs` (selftest,
  leaf, walk, slot, TLB-operation, ring-word and trace vectors) have no
  platform gate and run on every host. Those in `src/vm.rs` (`wall_fence_vectors`,
  `wall_register_vectors`, `wall_ttbr_vectors`) replay the stage-2 map
  list, the TTBR1 words and the vCPU register list, and run on arm64 macOS
  only, like the rest of that module. The one in `src/vcpu.rs`
  (`wall_remap_needs_every_cpu_gone`, arm64 macOS) reads no file: it checks
  that a remap breaks the lane while a CPU of it exists and that a CPU made
  after a remap enters owing a flush of the VM, which the layer-3 proof
  starts from.
  `cargo +stable test -p wasmkernel-lane wall_` runs them alone.
- The `wall_` tests run in the default `cargo test`: never mark one
  `#[ignore]` or gate it behind an environment variable or a feature. A red
  one means the model or the code changed the wall: find which, then change
  the code, the model, its proofs and the vectors together, and
  `docs/wall.md` if what it says changed.

## JIT

kwemu compiles hot blocks to small wasm modules and asks the host to put
each into a slot of the kernel's function table. The host compiles it on
Cranelift inside the call, with the kernel's Engine, and allows only the
imports `env.memory` and `env.table`. A compile costs about 2 to 4 ms,
V8's about 0.15 ms (2026-11-25), so code that gets hot starts slower than
on Node. kwtest's kernel run takes about as long as on Node (1.07 s
against 1.09 s with the JIT, 2.22 s against 2.07 s without; Apple M5 Pro,
2026-11-25).

What the host offers (`kw_host_jit_caps`), as Node's `js/core/jit.ts`:
51 (available, 32-bit memory, the table, SIMD) always; bit 10 (the wide
multiplies, `CAP_WIDE_MUL`) when the engine compiles Node's `WIDE_MUL_PROBE`
(the engine enables wasm wide arithmetic, so it does; the probe runs once
per process, before the kernel starts; Node 24 lacks it, so bit 10 is off
there); bit 6 (fused
multiply-adds) when Node's FMA probe passes on the kernel's Engine, which
Cranelift does on arm64 and on x86_64 with AVX and FMA (the probe runs
once per process, before the kernel starts); bit 7 (tail calls) unless
`KW_JIT_TAIL=0`, since wasmtime always has tail calls; bit 8 (module
format v2) only with `KW_JIT_V2=1`; bit 9 (chaining) with bit 7 unless
`KW_JIT_CHAIN=0`. That is 1779 on arm64 (Node 24's 755 plus bit 10), and 1787 with a shared
memory (bit 3, `CAP_SHARED`: the SMP kernel's modules import it). Turning
wide arithmetic on changed the engine's compatibility hash, so the
kernel's compile cache was rebuilt once. There is no variable for bit 10
(Node has none). The variables are read
once, when the options are made (`Options::jit_tuning`); another value
counts as unset.

A compile that works answers its cost, as Node's: compiles 1 to 63
answer 0 (they carry the engine's warm-up), and the 64th is the first
judged, by the time of all compiles so far per KiB of module: 1 under
68 µs/KiB, 2 at or above, and after a 2, 1 again only below 54.
`KW_JIT_COST=1` or `2` pins the answer. Cranelift's compiles cost 471 to
497 µs/KiB (Debian's Perl work, Apple M5 Pro, 2026-12-02), far over 68,
so from the 64th compile on the answer is 2 and kwemu doubles its
compile threshold.

A/B on that Perl work (Apple M5 Pro, 2026-12-02, three rounds): chaining
on against off, median of the per-round sums of the six kernels 3.17 s
against 3.33 s (0.952), so chaining stays on. The cost rule against a
pin to 1: the kernels' sum 0.988, but the whole boot 12.50 s against
12.07 s (medians of 3 boots; likely the warm-up); kept as Node's rule,
to be measured again.

wasmtime frees a module only with its Store, so a run keeps every module
it compiled. The budget (`--jit-budget N`, default 8192; a module costs
about 95 KiB of host memory, measured 2026-11-25, so about 0.75 GiB at
the budget) counts modules, for the whole machine: one count that every
CPU takes from, and the budget line is logged once, so the promise holds
for any CPU count. Each CPU has its own `JitHost`, table and counters, and
its Store's instance limit is the budget plus 16. When it is used up, the
JIT reset frees the modules (Snapshots, below): the host restarts the
kernel's code from a copy of its memory on fresh Stores, and the count
starts again. With `--no-jit-reset` (`Options.jit_reset = false`), or a
kernel without `kw_resume`, later compiles are refused instead, `[host]
JIT budget used up (N modules): new code runs on the interpreter` is logged
(at the next yield or idle wait), and kwemu runs new code on its
interpreter. Compile-heavy shell work uses up 8192 modules in about 95 s
(2026-11-25). `--stats` prints the
JIT counters in the format of `js/cli.ts`, where both hosts have the
number.

## Snapshots (`snapshot.rs`, `cycle.rs`, `clock.rs`)

`{save=FILE}` and `{suspend=FILE}` in `--input`, `--restore FILE`,
`Machine::snapshot` and `Options.restore` save a running machine and bring
it back, as `js/cli.ts` and the SDK do. The owner's decision: a snapshot
file crosses between Node and this host both ways. It is the same `KWSNAP1`
file, the same JSON shapes of every device and the same disk identities, so
each host restores the other's file (the tests do it in both directions, at
1 and 2 CPUs). The JIT reset, which uses the same mechanism, is on by
default (`Options.jit_reset`, `--no-jit-reset`; also the owner's decision).

- **The file** (`snapshot.rs`, `snapshot/file.rs`). `Snapshot` holds the
  header values, the console input, the disk states, the device states, the
  ttys and a `MemImage`: only the used, non-zero chunks of 65,536 bytes
  (`CHUNK`), so a 512 MiB machine with 22 MiB in use costs 22 MiB. The
  header's top-level keys are in Node's order. A device state is a
  `serde_json::Value` per kind (absent, `null` for not started, or an
  object), and an unknown kind is kept and written back, so item 7's
  devices fit. Decoding is bounds-checked: `snapshot: the file is cut
  short`, `snapshot: the header is not JSON (E)`, `snapshot: the header has
  no valid NAME`, `memoryBytes` that is not a multiple of 64 KiB or is above
  4 GiB, a chunk past the memory's end, and `snapshot: a 64-bit memory; this
  host runs 32-bit kernels`. A repeated chunk index: the last wins. Writing
  goes through a temporary file in the target's folder, `sync_all`, a
  rename and a folder sync, so a failed write leaves neither file.
  `write_file_unless(path, given_up)` checks `given_up()` before the
  rename and gives the write up there (the CLI's `{suspend=}` passes its
  commit's token, so a write given up after a timeout or a stop leaves FILE
  as it was, as js/cli.ts).
- **Compressed files.** With the cargo feature `zstd`,
  `Snapshot::write_file_zstd(path, level)` writes the same `KWSNAP1` bytes
  through a zstd encoder (the same temporary file, rename and folder sync;
  it returns the size on disk). `Snapshot::read_file` tells the two formats
  by the first four bytes (zstd's magic `28 B5 2F FD`), so a caller reads
  either with one call. Decompression stops at the cap of 4 GiB of memory
  plus its chunk indexes (4 MiB) and 64 MiB of header: a bigger stream is
  not a snapshot. Without the feature a zstd file is refused with `PATH: a
  zstd-compressed snapshot needs the zstd feature`, and `write_file_zstd`
  does not exist. A snapshot of a booted base shell measured 20.7 MB raw
  and 2.3 MB compressed. Node writes and reads plain files only.
- **One clock** (`clock.rs`). `MachineClock` is `t0` and an offset behind an
  `Arc`; every guest clock read (CPU, WASI) uses it. A restore sets the
  monotonic clock to the snapshot's `monotonicMs` before any CPU runs. A
  hold's continue advances it (below).
- **The request.** `Control::snapshot` (and `Machine::snapshot`) blocks its
  caller, never a CPU thread. It refuses with `snapshot: the kernel is not
  running` and `snapshot: one is in progress`. CPU 0 takes the request in
  `device_irqs` and ORs `WASM_IRQ_SNAPSHOT` (bit 8) into its word, plus
  `WASM_IRQ_DROP_CACHES` (bit 11) when `drop_caches` (default `stop ||
  commit`) says so. A kernel without `kw_resume` is refused (`snapshot: this
  kernel cannot resume one (no kw_resume)`), and so is a disk that cannot be
  saved (`snapshot: disk wda: NAME keeps its writes in memory only, and a
  snapshot does not save them`), before the raise. The kernel parks every
  task, holds the other CPUs and calls `wasm_snapshot_point` on CPU 0.
  Every failure is a `SnapshotError` whose kind sits beside Node's text, so
  no caller matches the text: `Busy` (work in flight, one in progress; a
  later try may work), `Ended` (not running, or ended before the point),
  `NotCommitted` and `Failed` (the rest).
- **The point.** In Node's order: no request, `-EBUSY`; `result != 0` gives
  `snapshot: errno N` (and `, WHO did not park`) and answers 0; the channel
  thread is asked for its state (`Request::SaveState`, bounded at 2 s,
  `CHANNEL_WAIT`, else `snapshot: the guest channel did not answer`); work
  in flight is refused as `snapshot: block requests, network frames, vsock
  packets, shm requests in flight` (the ones that are) with `-EBUSY`; the
  disks are sealed in order (`snapshot: disk wdX: MSG`); then the used
  memory is copied (the free pages the kernel names are left out and
  restore as zeros), with the monotonic ms, the console size, the queued
  input (a copy, not consumed), and each device's state. Then, by kind: a
  commit runs (below); a stop goes to discard mode and ends the machine
  with `stopped after a snapshot` (exit 0); else the snapshot is delivered
  and the kernel runs on. The request ends with `snapshot: the kernel ended
  before its consistent point (REASON)` if the machine ends first.
- **Discard mode.** The held CPUs of an SMP machine call no import until CPU 0
  releases them (`kw_park_hold`), and wasmtime cannot end a thread inside a
  wasm wait, so the host cannot end them at the point. CPU 0 answers 0 and
  `Shared.discard` is set: console output is dropped and input gives
  EAGAIN, the device imports of CPU 0 are inert (block gives `-EIO`, net
  and vsock send drop, shm answers 0, every driver `init` gives `-ENODEV`,
  `wasm_sync_begin` and `wasm_sync_end` count nothing),
  the clock hooks and `device_irqs` are skipped, `kw_host_jit_compile`
  answers -1, `wasm_cpu_start` answers -38 and a second `wasm_snapshot_point`
  answers `-EBUSY`. Each CPU ends at its next stop point. An exit or a trap
  in that window records nothing at a reset, and a stop's exit is already
  recorded.
- **Disks.** Seals run inside the import: `fdatasync`, then the `.kwsnap`
  sidecar (disks, below), so a snapshot is delivered only after its disks
  are durable. The identity strings are Node's (`file uid=U size=N`,
  `file-ro size=N`, `base ...`, and a distro disk's `distro FS size=N
  uuid=... label=... head=H` with Node's `hash53`); `images.rs` computes
  them and the tests compare them with strings Node computed for the same
  files.
- **Commit and hold.** `SnapshotOptions { stop, drop_caches, commit,
  commit_timeout, hold }`. The closures run on a thread `snapshot-commit`,
  never on a CPU. CPU 0 waits inside the import for the commit's answer, for
  `commit_timeout` (default 30 s, `SNAPSHOT_COMMIT_TIMEOUT`, awake time as
  `Instant` is) or for a stop request (looked for every 10 ms); a stop
  cancels the token. A commit that fails, panics (the panic's message is the
  reason) or times out answers `snapshot: not committed (WHY); the kernel
  runs on`, or `; the kernel has ended (REASON)` when the machine stopped
  meanwhile; `SnapshotError::NotCommitted { timed_out }` carries which. A
  commit that works stops the machine there. With a `hold`, the decision
  comes after the commit with no timeout: `Continue` runs on, `Stop` or a
  panic stops. On a continue, if the wall clock ran more than 1,000 ms
  ahead of the monotonic one over the wait (`HOLD_CLOCK_LAG`), the guest's
  clock is advanced by the difference and `[host] snapshot: the host's
  monotonic clock fell N.N s behind its wall clock while the kernel waited;
  the guest's moves on by that` is logged. A hold's panic logs `[host]
  snapshot: the hold failed (WHY); stopping at the snapshot`. During a hold
  `sync()` answers at once and a new request gets `one is in progress`.
- **The restore order** (`Options.restore`; the texts are Node's, each with
  `snapshot: ` in front). First, before the kernel is read: the CPU count
  (`the snapshot has N CPU(s), this machine has M`; `Options.cpus` 0 is not
  given and takes the snapshot's), then the mounts (every saved mount must
  be given with the same read-only flag). Then the kernel is read, the SMP
  kernel derived with the effective count and the count the kernel
  granted is checked. Then the disks are opened and compared (missing, not
  in the snapshot, not the same disk, written after it, changed by another
  program), then the devices (vsock, shm, network present or not as saved;
  display, sound, soundIn, camera and gpu are never present here; the
  network's MAC is checked). The memory is made at the snapshot's size
  (`--mem`, the swap flags, the initrd and the command line do not apply),
  the kernel is
  instantiated, `kw_resume` and the fingerprint (`linux_banner`, 512 bytes,
  trimmed) are checked, the image is copied in (a chunk below `_end` that is
  not in the snapshot is zeroed), CPU 0's word is written (`IRQ_CONSOLE` or
  0), the console size and the clock are set, the devices are restored
  (vsock with the mounts and the keep set, shm, the network, which starts
  its loop as `init` would), the saved input is queued, and CPU 0 enters
  `kw_resume`. A secondary CPU is entered at `kw_secondary_resume`
  (`Smp::new` with `resume`). A mount given but not saved starts before
  `kw_resume`. A refused restore ends the boot with exit 1, and
  `Machine::start`'s `StartError` has the kind `RestoreRefused` (the CPU
  count, mounts, disks, devices, another kernel build, no `kw_resume`); a
  saved state this host cannot load again is `Other`, as every other failure.
- **The guest channel.** A mount's 9p state (connection counters, fids,
  open files reopened by path) is saved and restored in Node's JSON
  (`p9.rs`, `mounts.rs`); a file that is gone answers ESTALE. A connection
  that is not quiet refuses the save (`the connection is S`, `data on the
  way`, `a shutdown on the way`). `wasm_driver_vsock_keep` answers 1 for a
  `(guest port, host port)` in the keep set and 0 for any other, so kwvsock
  resets the rest. Detachable sessions are listed in the header's `ttys`,
  and `Machine::attach(id)` reaches them after a restore. Not saved:
  WASI programs, host commands, forwards, plain sessions and TCP state.
- **The JIT reset** (`jit.rs`, `machine.rs`; the memory growth fix).
  wasmtime frees a module only with its Store. When `JitBudget::take`
  fails (8,192 modules, JIT above) and `Options.jit_reset` is on and the
  kernel exports `kw_resume`, the budget asks for a reset and CPU 0 raises
  bit 8 alone (no drop caches; a user request goes first), at its next
  `sched_yield` or `poll_oneoff` or, while it is busy, at its next clock
  read (`cycle::raise_wanted_reset`; the kernel reads the clock at every
  slice end). Raised only at CPU 0's next idle, the park came just after a
  task began to wait, and a wait that does not restart ended with EINTR
  (a vsock connect to a port where nothing listens: kwtest at 2 CPUs with
  `--jit-budget 16` failed 1 run in 3). At the point the
  host copies the used chunks into a `MemImage` (no busy check and no
  seals: the devices' host state stays in this process), sets discard, and
  answers 0. The old CPUs end (the secondaries within 2 s, or `[host]
  fatal: jit reset: CPU N did not stop`, exit 255), their Stores are
  dropped on their own threads with every JIT instance, and the machine
  builds a new core on the same Engine and Module: a fresh memory, a fresh
  `JitHost` with the budget counted again, the same devices, the image
  copied in, `kw_resume` (and `kw_secondary_resume`). Word 0 gets the bit of
  every device whose driver started (and `IRQ_SYNC` while a sync waits), so
  an interrupt taken just before the copy is not lost. `Request::KeepAll`
  (2 s) puts every connection the host has not closed (connecting and
  closing ones too) into the keep set, after draining the guest packets
  still queued; if the channel does not answer, the reset goes on with an
  empty keep set and logs `[host] jit reset: the guest channel did not
  answer; the guest resets its connections`. A park that fails backs off for
  1 s, doubling up to 64 s (`RESET_BACKOFF_FIRST`, `RESET_BACKOFF_MAX`);
  compiles stay refused meanwhile. The first failure and the first wait of
  64 s log `[host] jit reset: the park failed (errno N, WHO did not park);
  next try in S s` (without `WHO did not park` when the kernel names none). The clock is untouched, so the guest sees
  a pause. One line is logged per reset: `[host] jit reset: the budget of N
  modules was used up; the kernel's code restarted from a copy of X.X MiB
  in T ms`; with resets on the `JIT budget used up` line is not logged, and
  `--stats` adds `, resets N` to the `[host] jit:` line. The peak is two
  copies of the used memory (the image and the new memory). The guest's
  JIT code starts cold, and kwemu runs on its interpreter until it is hot
  again. With `--no-jit-reset` (or without `kw_resume`) the budget behaves
  as in JIT, above.
- **Thread rules** (adding to T1 to T6):
  - S1. T1 holds across a reset. Each Store is made, run and dropped on its
    CPU's thread, and the old Stores are dropped before the new memory is
    made.
  - S2. Only CPU 0 reads guest memory for a snapshot, inside
    `wasm_snapshot_point`, while every other CPU is held. Only CPU 0 writes
    the image at a restore or a reset, before any task runs and before any
    other CPU starts.
  - S3. After the copy of a snapshot the machine will not run past, every
    CPU is in discard mode until it ends.
  - S4. The channel thread answers `SaveState`, `RestoreState` and
    `KeepAll` without waiting on CPU 0; CPU 0 waits for it at most 2 s.
  - S5. Commit and hold closures run only on the `snapshot-commit` thread,
    and a refused request's closures are dropped on a `snapshot-drop`
    thread (leaked if no thread can start), never on a CPU thread. CPU 0's
    waits are bounded or end on a stop request. A closure that never
    returns keeps its thread, never a CPU.
  - S6. The clock's offset changes only while no CPU runs or every CPU is
    held, and only grows while CPUs run, so no CPU sees the clock go back.
  T3 gains two host bits: 8 and 11.
- **The CLI.** `--restore FILE` is read before anything starts (`[host]
  cannot load the snapshot REL: MSG`, exit 1) and prints `[host] restoring
  REL (N MiB[, C CPUs])` (the CPUs only above 1); `--cpus` defaults to the
  snapshot's count, and the distro to the one its first disk names.
  `{save=}` and `{suspend=}` queue to one `snapshot` thread, which takes
  and writes them in order while the input goes on. A saved file prints
  `\n[host] snapshot: FILE, X.X MiB of Y MiB (F MiB free left out, parked
  and copied in T ms, written in W ms)`, a failure `\n[host] snapshot
  failed: MSG`. `main` waits for the queue after the run returns. A
  `{suspend=}` writes FILE inside the snapshot's commit (600 s), so the
  kernel runs on when FILE cannot be written, and a stop while it writes
  gives it up (the stop's exit code, FILE as it was), as js/cli.ts.
- **Tests.** The rows that boot a real kernel need `UNKERNEL_TEST_KERNEL`;
  those that restore Node's files need `UNKERNEL_TEST_NODE_SNAPSHOTS` (a
  folder of files Node saved), and `UNKERNEL_TEST_SNAPSHOT_OUT`,
  `UNKERNEL_TEST_SMP_SNAPSHOT_OUT` and `UNKERNEL_TEST_MOUNT_OUT` make the
  tests leave their files for Node to restore. `restoretest.rs`,
  `smpsnaptest.rs`, `chansnaptest.rs`, `holdtest.rs` and `resettest.rs`
  hold them.

## Disks

- The distro image is /dev/wda, then each `--disk` in order, then the
  data disk: 16 at most (the kernel's `KWBLK_MAX_DEVS`), counted before
  anything is opened. A disk that does not open ends the boot with one
  line and exit 1, before the compile.
- A file is read and written in place (`pread`, `pwrite`; FLUSH is
  `sync_data`: `F_FULLFSYNC` on macOS, `fdatasync` on Linux), flags
  FLUSH, or RO and FLUSH with `:ro`. Past the end of a file that another
  program made shorter it reads zeros. A URL is read-only (RO); without
  `:ro` it is under an overlay.
- The overlay (`--snapshot` over a writable file, a URL without `:ro`)
  keeps the writes in memory, in 4 KiB blocks with a mask of the sectors
  written, so a write never reads the base; flags FLUSH, DISCARD and
  WRITE_ZEROES. The writes are gone at exit.
- The distro image is a file, read-only, or a URL held to the size and
  ETag (or Last-Modified) of its first answer. Its head must be an erofs
  or ext4 file system; a label other than kwroot is one warning line.
- `--data FILE` takes FILE by `--disk`'s rule (`FILE:ro` is FILE
  read-only, unless a file has the whole name). A missing FILE is made,
  sparse, from `--data-template`, else the bundle's `unkernel.datadisk`,
  else `vendor/build/disk/kwdata.kwsparse.gz` under the current
  directory (gzip unpacks to 256 MiB at most), through a temporary file
  (Distro images and the default kernel, below) and a link that never
  replaces a file; `--snapshot` applies to it after that. It logs
  `[host] data disk: created FILE (N MiB) from ...` and
  `[host] data disk: FILE is /dev/wdX`.
- Requests (`block.rs`) get Node's checks in its order, and these: at
  most 128 segments, each inside guest memory and together the request's
  length, in whole sectors, else -EIO; `info` outside guest memory is
  -EFAULT. A disk error is -EIO; a disk's first one is logged as
  `[host] block: wdX op N @OFFSET+BYTES: why`, later ones are not.
- File disks and overlays over files answer at once. An HTTP read of
  chunks that are not here is pending (submit returns 1): a fetch
  thread's answer goes into `Completions`, which ends the idle wait, the
  next `sched_yield` or `poll_oneoff` raises bit 3 of `wasm_host_irqs`,
  and `wasm_driver_block_reap` reads the chunks and returns the request
  with its status at @28.
- HTTP (`http.rs`, Node's `HttpBase`): 256 KiB chunks, kept in memory for
  the run. The open asks for chunk 0, which gives the size, the
  validator and the distro header. Misses go out in runs of 16 chunks at
  most, on 4 fetch threads per disk; a sequential reader gets read-ahead
  windows of 1 MiB, doubling to 4 MiB. The header's prefetch is one
  request (a GET without Range when it is the whole image, as Alpine's);
  one over 64 MiB is not fetched, with one log line, since the server
  chose its size. The warm set comes in 4 MiB pieces after the first
  read in it. A distro URL and a `:ro` URL hold every later answer to
  the open's size and validator, others only when there was a
  validator; a changed image, a body shorter or longer than asked, or
  one with a `Content-Encoding` other than `identity` is -EIO (at the
  open, the open fails). Connect and each read time out after 30 s. A
  stop (power off, `--timeout`, a signal) ends the fetches in flight at
  once. Redirects are followed; no proxy comes from the environment.
- A writable file with a `FILE.kwsnap` (`{"uid", "gen"}`, which the
  SDK's snapshots write) gets its `gen` raised before the run's first
  write, through a temporary file, a rename and a sync of the folder; if
  that fails, the write fails. A file without one gets none. An
  unreadable one refuses the disk; a read-only disk ignores it.
- No flush at exit or on a signal: every write is in the file when its
  request ends, as in Node. A clean `poweroff` lets the guest unmount
  first.
- `{sync}` in `--input` logs `[host] sync requested`, raises bit 4
  (IRQ_SYNC) at the next `sched_yield` or `poll_oneoff`, and waits up to
  10 s, on its own thread; the script goes on at once. A kernel that
  imports `wasm_sync_begin` and `wasm_sync_end` (unkernel 6a1d57d on)
  reports each sync it runs: the wait ends once a sync that began after
  the request has ended and the newest flush of each persistent disk (a
  writable file, not under an overlay) started by the end of that sync
  has succeeded. An older kernel keeps the earlier rule: a FLUSH that
  succeeded after that raise on every persistent disk. Then it logs
  `[host] sync: block flush after N ms`, or
  `[host] sync: no block flush within 10 s` and clears bit 4, which a
  kernel without IRQ_SYNC never does. Without a persistent disk the
  flush line comes at once.
- `--stats` with disks adds Node's line after the JIT line:
  `[host] block: R reads (X MiB), W writes (Y MiB), F flushes, D
  discards, A async`.

## Distro images and the default kernel

- `--distro NAME` is `vendor/build/distro/NAME.erofs` (`.ext4` first
  when the kernel has no erofs driver) under the current directory, also
  outside a source checkout. Without one, a checkout (a directory with
  `kernel/build.sh`) exits 1 with the build hint; elsewhere the release's
  image is used. The default kernel is `vendor/build/bundle/unkernel.wasm`
  under the current directory when it is there or the directory is a
  checkout, else the release's `unkernel-up.wasm`.
- **An image's hash as its identity.** The library's `Distro::File { path,
  sha256 }` (`Distro::file(path)` has none, and so does the CLI's) may carry
  the image's SHA-256 as 64 lowercase hex digits (else the start fails with
  `NAME: sha256 must be 64 lowercase hex digits`). The hash is not checked
  against the file's bytes: the caller vouches for it. A snapshot then
  stamps the disk `sha256=<hex>` in place of the file's path, size and
  mtime, so it restores from any copy of the same image, a re-download or
  another path. The restore compares the stamps and answers in Node's four
  texts (`js/core/snapshot.ts`, `stampMismatch`), `wda` being the disk's
  letter:
  - both have a hash and they differ: `disk wda (NAME) was given the SHA-256
    H1, the snapshot's image has H2`;
  - the snapshot has a hash and none was given: `disk wda (NAME): the
    snapshot knows this image by its SHA-256 (H): give that as the distro's
    sha256`;
  - one was given and the snapshot has none: `disk wda (NAME) was given a
    SHA-256, but the snapshot knows this image by its source (STAMP):
    restore without sha256`;
  - neither has one: `disk wda (NAME) was changed by another program after
    the snapshot (STAMP, now STAMP)`, and for a distro image that text ends
    `, or it is the same image from another file or URL (a snapshot taken
    with the image's sha256 restores from any copy)`.

  Another image (the identity covers the file system, size, UUID, label and
  head) is `disk wda (NAME) is not the disk of the snapshot (NAME)`, hash or
  no hash. `default_cache_dir()` is the compile cache folder the CLI uses
  (`$XDG_CACHE_HOME/wasmkernel`, else
  `~/Library/Caches/wasmkernel` on macOS or
  `~/.cache/wasmkernel`; `None` without an absolute home) and the
  default of `Options::cache_dir`, public so that an embedder can share it.
- The release is `UNKERNEL_RELEASE_URL` (a folder with `page.json`,
  `distros.json` and their files), else the tag the binary was built for
  (`UNKERNEL_RELEASE_TAG` at build time), else the tag in
  `<cache>/latest` (the home cache's, then the temporary folder's), else
  the newest release's, read once from
  `releases/latest/download/page.json` and kept in the cache the run
  writes; when no folder can take it, the run logs one line and goes on,
  and the next run reads it again. A run that uses it logs
  `[host] release TAG (URL)`. When the release of a tag read from
  `<cache>/latest` answers 404, the message says that removing that file
  looks up the newest release again.
- The cache is that of `js/cli.ts`, with a folder per tag (for a URL,
  `url-` and 12 hex digits of its SHA-256, as Node names it), in two
  places. `UNKERNEL_CACHE_DIR` names it alone. Else it is the home
  cache, `$XDG_CACHE_HOME/unkernel` or `~/.cache/unkernel`
  (`XDG_CACHE_HOME` and `HOME` count only when they are absolute), then
  `<tmpdir>/unkernel-cache-<euid>` (`TMPDIR`, else the system's
  temporary folder; `/tmp` when `TMPDIR` is empty or relative). When
  there is no home, or the home cache is missing and cannot be made (a
  read-only or missing `HOME`, as in many containers), the temporary
  folder is the cache alone. Otherwise a run reads the home cache first,
  then the temporary folder, and writes (a download, its index and
  record, and `latest`) to the home cache when it can write the
  release's folder there (`access(2)` with the effective ids; Node's
  check uses the real ones), else to the temporary folder, which is made
  then. So a home cache that cannot be written (read-only, or root's in
  a container) serves the files it holds, and a file it lacks is
  downloaded once to the temporary folder, where later runs find it.
  When neither can take a download, the run ends with exit 1: `no folder
  for the downloads (tried HOME_CACHE and TEMP): ...; set
  UNKERNEL_CACHE_DIR`.
- A versioned release never changes: a file is taken from the cache,
  with no request, when the cached index in one of its folders lists it
  and the file there checks. Otherwise, and on every run of a URL
  release, which can change in place, the index (`distros.json`, and
  `page.json` for the default kernel) is read from the release first
  (the first cached copy only when that fails), and the folders are
  looked at again against it. A cached file checks when it is there
  with the listed size and either its record (below) says so or its
  SHA-256 is the index's. When no folder has it checked, the file is
  downloaded to a part file in the folder the run writes, checked
  against the index's size and SHA-256, and renamed over its name; each
  download logs `[host] downloaded URL (N bytes) to PATH`. A
  file that failed the check is removed before the download, so that no
  run takes it from the cache meanwhile, unless another host has put its
  checked one there since. An index read from the release is kept beside
  the file, in the folder the file is found in or downloaded to, and
  written only when it differs from the copy there; one that cannot be
  written is one log line, and the run goes on with the index in memory.
- The record of a check is Node's `FILE.verified`,
  `{"size":N,"mtimeNs":"M","sha256":"H"}`: written (0600) after a
  download, with the part file's stats, and after a hash that matched,
  with the stats from before the hash. It is read only when it is a
  regular file of ours or root's that the group and others cannot write,
  and trusted while its size and mtime (in ns) are the file's and its
  hash is the index's. So a record from either host saves the other a
  full hash, and a change in place that moves the mtime is hashed and,
  when it fails, downloaded again. Writing it is best effort with no log
  line: where it cannot be written (a cache of root's) each run hashes.
- The folders are made with mode 0700, downloads are 0600. The folders
  and the files must not be symlinks, must be ours or root's (the
  temporary folder ours, since others share the temporary directory),
  and must not be writable by the group or others. A home cache, or its
  release's folder, that breaks this ends the run with exit 1, naming
  it, and is not replaced by the temporary folder; a temporary folder
  that breaks this is not read, and a run that has to write there ends
  with the message above, which names the home cache too; such a file is
  downloaded again. A cache of root's, as a container image can bring,
  is read, and nothing has to be written there while it holds the files
  and a URL release's indexes are unchanged.
- Temporary files (a download's `FILE.part-<pid>-<nonce>`, and
  `FILE.tmp-<pid>-<nonce>` for an index, a record, a compiled kernel, the
  data disk and a `.kwsnap`; the nonce is 16 hex digits) have a name of
  their own per attempt and hold a `flock` while they are written. A
  leftover is removed when no process holds its lock: before a new
  temporary file of that file is made, and, for parts, when a run takes
  the file from the cache. So a host that was killed meanwhile never
  blocks a later one, also where every host is pid 1 (containers on one
  cache). Node's names (`FILE.tmp-<pid>-<8 hex>`, and `FILE.tmp-<pid>`
  and `FILE.part-<pid>` of its older versions) have no lock: such a
  leftover is removed only when its pid is gone from this host's pid
  namespace, so a Node run in another one on the same cache (another
  container) can still lose an index or a record it writes, which Node
  takes as not written. Node's image downloads are `FILE.tmp-` names
  too, which this host does not look for (its image parts are
  `FILE.part-`): a killed Node download's part stays, as in Node.

## Network

- kwnet is served on CPU 0. `wasm_driver_net_init` writes the MAC
  (`52:54:00:12:34:56`) and starts the network thread on its first call;
  without a network it returns -1, with a MAC outside guest memory
  -EFAULT. `_send` copies the frame and returns its length, `_rx_len`
  reads the first frame's length and takes nothing, `_recv` takes the
  frame, and `_recv` with buffer 0 drops one. `Options::net` is None by
  default (no device, as Node's SDK); the CLI gives one unless `--no-net`,
  which also ignores `--net-mtu` and `--net-wisp`, as in `js/cli.ts`.
- Two queues sit between the CPU thread and the network thread, so only
  the CPU thread touches guest memory. The send queue holds 512 frames; a
  frame past it, longer than 14 + 65535 bytes or outside memory is
  dropped. The receive queue holds the policy's cap in bytes (16 MiB in
  the CLI; at least four largest frames, about 256 KiB, so that a frame
  that waits for room fits once the guest has taken the queue down to
  three quarters). Over the cap UDP, ICMP, ARP, DHCP, DNS, RST and SYN-ACK
  frames are dropped; TCP holds its data, FIN, resends and window probes
  until the guest has taken the queue down to three quarters, and an ACK
  that did not fit is sent then.
- Bit 2 of `wasm_host_irqs` is raised once per frame the receive queue
  accepts, at the next `sched_yield` or `poll_oneoff`, as Node raises it:
  frames the guest leaves queued (`eth0` down) do not raise it again, so
  the CPU does not spin. A frame into an empty queue ends the idle wait.
- The network thread (`netloop.rs`) owns the stack and the backend and
  runs a `mio` loop over the guest's frames, the backend's events and the
  timers. It starts at the first `net_init`, so a kernel that never calls
  it costs nothing. At the machine's end it closes every connection and
  stops within 2 s, else it is left running with
  `[host] net: the network thread did not stop within 2 s; left running`.
- The stack (`netstack.rs`) does no I/O. The guest is 10.0.2.15/24, the
  gateway 10.0.2.2 (MAC `52:55:0a:00:02:02`), DNS 10.0.2.3. It answers ARP
  for the subnet; DHCP with a lease of one day, and `--net-mtu` as option
  26, which the guests do not apply: the base shell, Alpine and Debian
  share the base's lease script, which ignores option 26, so the MTU stays
  1500, as on Node; ICMP echo to 10.0.2.2 and 10.0.2.3, and
  "administratively prohibited" for echo to a remote address, since
  neither backend pings; DNS A queries through the backend, with TTL 60,
  NXDOMAIN for a name that is not there and SERVFAIL for other errors
  (other types get NOERROR without answers). TCP ends in the stack: MSS
  1460, window scale 4, a receive window of 256 KiB, resends from 1 s
  doubling to 8 s and a reset after 8, and the backend paused when 512 KiB
  wait for the guest and resumed below 256 KiB. UDP is one flow per guest
  port and remote, 256 at most (the least recently used goes), closed 60 s
  after its last datagram either way. The backend is never asked for the
  stack's own subnet (but 10.0.2.2 with host loopback), 0/8, 127/8, 224/4
  or 255.255.255.255. No inbound connections, IPv6 or fragments, as Node.
- The direct backend (`netdirect.rs`, the CLI's default, Node's
  `js/node/net.ts`): the host's sockets, non-blocking, with a 20 s connect
  timeout; one connected UDP socket per flow, which keeps 64 datagrams
  and 256 KiB while it cannot send; 10.0.2.2 is the host's 127.0.0.1.
  Names go to `getaddrinfo` (IPv4) on a pool of 4 threads, so the host's
  `/etc/hosts` and resolver apply; at most 256 lookups are in flight, and a
  query past them gets SERVFAIL. An embedder may replace `getaddrinfo` once
  per process with `wasmkernel::set_resolver(f)` (a second call gets `f`
  back), for the machines started after it: `f` answers the addresses, or
  `LookupError::NotFound` (NXDOMAIN) or `Failed` (SERVFAIL).
- The Wisp backend (`netwisp.rs`, `--net-wisp URL`, Node's
  `js/core/net-wisp.ts`) carries the guest's TCP connections and UDP flows
  as streams of one Wisp v1 WebSocket (`ws://`, or `wss://` with rustls;
  `http://` and `https://` stand for them, as in Node's WebSocket), on a
  thread of its own, within the server's CONTINUE credits. The first
  stream starts the connect, which times out after 10 s; after a failure
  new streams end at once for 5 s. 10.0.2.2 is not the host's loopback
  through Wisp, so the guest reaches a host server by a name the server
  resolves (`localhost`).
- Wisp has no DNS: a lookup gives each name a fake address in
  198.18.0.0/15 (2^17 - 1 names; when the table is full, the least
  recently used name gives up its address), and a connect to it sends the
  name, which the server resolves. Every name resolves, and a bad one
  fails at the connect, as a reset. A connect succeeds at once (Wisp has
  no connect answer) and the guest's FIN is not passed on (no
  half-close), as in Node.
- Flow control over Wisp: data to the server waits while 1 MiB is unsent,
  and when room frees the waiting streams send one DATA each in turn, a
  stream's new data behind the streams already waiting. A new stream's
  CONNECT may use 64 KiB above the most data waiting (1 MiB plus one
  DATA); past that the stream ends at once with `wisp: the server is not
  taking data`. UDP datagrams are dropped while 1 MiB is unsent, as in
  Node. From the server, a paused guest connection holds its own messages,
  and the thread stops reading the WebSocket while 4 MiB (each message
  counts 64 bytes more) wait for the network thread. A message reaches the
  stack in pieces of at most 64 KiB, and an empty DATA is dropped.
- The policy (`netpolicy.rs`) is checked before every host connect, new
  UDP flow and address of a DNS answer. Its open preset is Node's reach:
  every address, DNS on, 10.0.2.2 the host's loopback (not through Wisp),
  no cap on TCP connections, 256 UDP flows, a receive queue of 16 MiB. Its
  closed preset denies the private, loopback, link-local and special-use
  ranges (Alibaba Cloud's metadata address 100.100.100.200 is in
  100.64.0.0/10), Azure's platform address 168.63.129.16 and the host's
  own addresses, keeps 10.0.2.2 from the host, and caps TCP at 256
  connections, UDP at 64 flows and the queue at 4 MiB. A UDP cap of 0
  opens no flow: each datagram gets port unreachable. The CLI uses the
  open one (`Net::cli`): the guest reaches whatever the host process
  reaches, as in Node. A library host starts from `Net::new(backend,
  policy)`, which takes the policy and adds only the default MAC; with Wisp
  it clears `host_loopback`, since loopback there is the server's. With Wisp the address rules see addresses only, not where a name
  goes, nor an address that a sniffed name or a verdict gives (it goes to
  the server as given, as a name would).
- Memory is bounded part by part, in bytes held: the receive queue by the
  policy's cap; the send queue at 512 frames (up to 32 MiB, outside the
  policy's caps); each TCP connection at 640 KiB toward the guest (the
  backend pauses at 512 KiB; the read that crosses it and the one more the
  pause lets through are 64 KiB each) and 256 KiB toward the host (the
  receive window); each direct UDP flow at 256 KiB; 256 DNS lookups; and
  with Wisp 1 MiB not yet written plus 64 KiB of CONNECTs, and 4 MiB read
  and not passed on plus one message of up to 4 MiB. A connection's
  buffers give their memory back when they empty. The number of TCP
  connections is not bounded under the open policy: with the direct
  backend the process's file-descriptor limit stops them, as in Node; with
  Wisp nothing does, since streams are not file descriptors. Under the
  closed preset with the direct backend a guest can make the host hold
  about 276 MiB at most: the 4 MiB receive queue, 32 MiB of send queue,
  256 connections at 896 KiB and 64 flows at 256 KiB.
- Limits:
  - Wisp v1 has no flow control from the server to the client, so once
    4 MiB wait for a paused guest, every stream of that guest waits until
    it reads (head-of-line blocking), and pings are not answered
    meanwhile.
  - Over `wss://` reads also wait while the server does not take our
    bytes, since rustls finishes pending writes before it reads.
  - The closed preset cannot know an operator's internal addresses in
    public space: an embedder adds them to `deny`, or lists what the
    guest may reach in `allow`.
  - The Wisp server's name is looked up on the WebSocket thread, which a
    stop cannot interrupt: the stop does not wait for it, and the thread
    ends when the resolver answers.
  - During an upload that keeps 1 MiB unsent, another stream's data goes
    out behind what the WebSocket thread already holds (up to 1 MiB and
    one packet), and the guest's UDP over Wisp is mostly dropped (Node
    drops UDP by the same 1 MiB rule).
  - When the WebSocket ends, as in `js/cli.ts`, each open connection is
    reset and the server's data the guest has not taken is lost; a
    connection the server had closed cleanly passes on its data and then
    its end.
- Log lines, on stderr: Node's `[net] tcp connect A:P: why`,
  `[net] tcp A:P: why`, `[net] tcp A:P: guest unresponsive, resetting`,
  `[net] udp A:P: why` (not twice in a row) and `[net] dns NAME: why`
  (the guest's bytes in NAME escaped as `\xNN`); this host's
  `[net] tcp connect A:P: timed out` (the stack's 30 s connect timer) and
  `[net] tcp A:P: the backend ignored pause, resetting`; Wisp's
  `[net] wisp connected: URL (handshake N ms, buffer N packets)`,
  `[net] wisp server URL unavailable; guest network offline`,
  `[net] wisp connection closed` and
  `[net] the wisp server refused a UDP stream; it may not carry UDP`. A
  policy refusal is logged once per destination, for 1024 destinations at
  most; the open policy refuses nothing. The host's own are
  `[host] net: cannot start the network: why` (then `net_init` returns
  -1) and `[host] net: poll failed: why`.
- `--stats` with a network adds a line after the block line:
  `[host] net: T frames out, R frames in, D dropped, C TCP connections,
  U UDP flows`. T counts every `net_send`, R the frames the guest took, D
  the frames dropped either way, C and U the TCP connections and UDP flows
  opened; all are 0 when the kernel never started the device.

## Network wrappers (`netroutes.rs`, `netsni.rs`)

Two wrappers around the network backend, as Node's `fetchRoutes` and
`policyBackend`, and one more backend kind. They are library features:
`Net.routes`, `Net.name_policy` and `NetBackendKind::NoHost`, all
re-exported from `lib.rs`; the CLI has no flag for them (Node's CLI has
none). Their owner's scope (item 7, 2026-12-07) is the server parts; they
are what a plugin that gives a tenant a provider by name, or per-tenant
egress rules, needs.

- **Composition (`netloop::make_backend`).** The inner backend (Direct,
  Wisp or none for `NoHost`), then the name policy around it when
  `Net.name_policy` is set, then the routes around both when `Net.routes`
  is not empty. The routes answer first, because they are the embedder's
  own capabilities; the policy sees only traffic that would leave the host,
  including a routed name's other ports, which go by name through it. A
  wrapper owns its inner backend, which gets a detached sink (its own queue
  and the loop's waker); the wrapper's `woken()` drains it, rewrites or
  drops events and pushes to the loop's sink, so the stack sees one ordered
  stream. `Backend::connect_host(id, host, port)` connects by name (Direct
  resolves on its 4 DNS threads and takes the first IPv4 address the policy
  allows, and checks an IPv4 literal as a one-address answer; a failed
  lookup closes with `getaddrinfo ENOTFOUND NAME`; Wisp sends the name in
  its CONNECT; the default refuses with `cannot connect to NAME by name`);
  `Backend::answers_name(name)` lets the stack look up a routed name even
  when `Policy.dns` is off.
- **Thread rules (N1 to N3, N5).**
  - N1: the network thread never runs embedder code. Route handlers and
    string-route fetches run on `net-route` threads (one per served
    connection); policy verdicts on the `net-policy` pool of 4 threads;
    their results come back as events through the loop's sink.
  - N2: a wrapper keeps each connection's event order (`Connected` before
    any `Data`, `End` before `Closed`, nothing after `Closed`) and never
    pushes an event for an id the stack destroyed.
  - N3: after the stack's `pause`, a served or gated connection pushes at
    most one more `Data` until `resume`. Bytes held while sniffing are at
    most `max_bytes` plus one guest segment, and count in `buffered`; so do
    requests queued for a route, by what each holds parsed (its strings, 64
    bytes per header and the request's own size, at least its head's bytes),
    so the TCP window closes on the memory they hold while they wait.
  - N5: a handler or policy that panics is caught on its own thread: a 503
    or a refusal, with Node's log line (and Rust's panic line on stderr). One
    that never returns keeps its own thread; the machine's end does not
    wait for it.
- **The caps.** At most 64 routed connections are served at once
  (`MAX_SERVED`, one thread each, counting live route threads, so a stuck
  handler keeps its slot); one past it is reset with
  `[net] fetchRoutes: 64 connections are being served; NAME:80 reset`.
  Policy verdicts run on at most 4 threads, started as jobs come (a stuck
  verdict holds its own connection, flow or lookup and one thread; four
  stuck verdicts stall every later connection, flow and lookup of the
  machine, so the closure must not block). Up to 254 routes
  (`MAX_ROUTES`). The names the policy remembers from the guest's lookups
  are the 4,096 most recent. Node has none of these caps.
- **Routes.** `Net.routes` is `Vec<(String, FetchRoute)>`; route N (from 1)
  is the address 198.51.100.N. `FetchRoute::Base(url)` fetches
  `http://NAME/PATH?Q` from `BASE/PATH?Q`; `FetchRoute::Handler` is a
  closure `Fn(RouteRequest) -> Result<RouteResponse, String>`, and `Err` is
  503 `fetch failed: MSG`. `RouteBody::Bytes` always sends Content-Length;
  `RouteBody::Reader` is chunked unless the handler gives `content-length`
  and no `content-encoding`. Request heads over 16 KiB are 431. A route
  answers GET and HEAD only, as Node's contract; a request with a body needs
  an extension of that contract. A name given twice keeps its first address
  and takes the later route. Status text comes from Node's reason table.
  String routes use `ureq` with the HTTP disks' settings (30 s connect and
  read timeouts, the bundled Mozilla roots for https) and ask for
  `identity`; a response that still has `Content-Encoding: gzip` or
  `deflate` is decoded with `flate2` and sent chunked (Node's fetch
  decodes), another coding is 502 `fetch failed: unsupported
  content-encoding X`, and a failed fetch is 503 with ureq's error text
  (Node: `fetch failed`).
- **Routed addresses are name addresses.** The address `Policy` does not
  apply to them (as for Wisp's placeholders), and routed names resolve with
  `Policy.dns` off, so a tenant with a closed policy still reaches its
  providers. `Net.cli(...)` leaves `routes` empty and `name_policy` None.
- **`NoHost`.** `NetBackendKind::NoHost` is Node's `fetchRoutes(undefined,
  ...)`: no host network, only the routes. Other names are NXDOMAIN, other
  connections are refused, there is no UDP. With `NoHost` a name policy is
  ignored without a log line (there is nothing to leave through).
- **The name policy.** `NamePolicy::new(decide)` has Node's defaults: 443
  sniffed as TLS and 80 as HTTP, 32 KiB (`max_bytes`), 10 s (`timeout`),
  connect by address (`connect_by_name` false). A connection to a sniffed
  port gets `Connected` at once; the first bytes are parsed for the SNI or
  Host (`sniff_tls`, `sniff_http`) and held until the verdict, then replayed
  after the inner `Connected`. The verdict is `Allow`, `Refuse` (a reset on
  a sniffed port, a refused connect on another, ICMP port unreachable for
  UDP) or `Connect { host, port }`. `PolicyInfo` has the transport, the
  address and port the guest chose, `dns_name` (the name the guest last
  looked up that gave this address, lower case; None after a lookup of a
  name that does not normalize, such as `x!.test`, gave it), the sniffed
  protocol and `name`. The policy is asked before the target is chosen:
  with `connect_by_name` or a verdict `Connect` with a host, it sees the
  guest's address. Only a routed name's other port reaches it as a name:
  host 0.0.0.0 and the name in `dns_name` (Node: the name as the host).
  UDP flows wait for a verdict, queued up to 64 datagrams and 256 KiB (Node:
  a count only). A UDP verdict that names a host refuses the flow with one
  log line, `[net] policy for udp A:P: a udp flow cannot go to H by name;
  refused`; a panicking policy logs `[net] policy for tcp A:P (NAME) failed:
  WHY` (`dns NAME` for a lookup) and refuses. Over Wisp, an allowed TCP
  connection to a placeholder with a `dns_name` goes to that name, the one
  judged, even when a lookup since gave the placeholder to another name. A
  UDP flow has no open by name: it goes to the placeholder's name when the
  verdict lands, so a lookup in between can move it.
- **Lookups and the name policy (not Node's).** The policy is also asked
  for each DNS lookup that would leave the host: `Transport::Dns`, host
  0.0.0.0, port 0 and the name in `dns_name` (lower case). `Refuse` answers
  NXDOMAIN without a log line and the inner backend never sees the name;
  any other verdict lets the lookup go on. So a closure must allow the
  lookups of the names it lets connect. Routed names are answered before
  the policy, and with `Policy.dns` off nothing is looked up or asked. The
  CLI has no name policy: every lookup goes to the host's resolver (Direct)
  or gets a Wisp placeholder, as in Node. `Transport`, `PolicyInfo` and
  `Verdict` are `#[non_exhaustive]` (a closure's `match` needs a wildcard
  arm; `PolicyInfo::new` makes one in a test).
- **What a rule by name holds.** SNI and Host are the guest's word, so a
  rule by name needs `connect_by_name: true`, and even then it binds only
  the first ClientHello or request head of a connection: later requests on
  a kept-alive HTTP connection, and the Host inside TLS, are not seen. A
  front end that routes by Host (a CDN) lets a guest allowed one of its
  names reach the other sites behind it (domain fronting); allowing an
  address or a name is allowing that server.
- **Logs.** Node's lines, with the route fetch's `[net] fetch http://NAME/PATH:
  WHY` (the guest's path escaped). A refused connect through a policy reads
  `[net] tcp A:P: connection refused by policy`.
- **Snapshot and reset.** Nothing of the wrappers is saved. A JIT reset
  keeps the network thread and its served connections (device state persists
  across a reset). A restore in a new process resets the guest's TCP; the
  restoring `Options` give the routes again, and the same order gives the
  same addresses.

## Guest channel

- kwvsock is served on CPU 0: guest CID 3, host CID 2.
  `wasm_driver_vsock_init` records the guest's CID and largest packet and
  tells the channel thread; without the device (`--no-vsock`,
  `Options::vsock` None) it returns -ENODEV, so the kernel registers no
  transport and a guest `connect()` fails with ENODEV. `_send` copies the
  44-byte header and the payload into the from-guest queue and returns 0.
  A payload over 65,536 bytes is -EINVAL and a pointer outside guest memory
  -EFAULT: both are dropped and counted (inside the crate), and the
  kernel reads them as taken. `_rx_len` reads the first packet's size,
  `_recv` copies at most `max` bytes of it and takes it (buffer 0 drops
  it; a buffer outside memory drops it and returns 0), and `_keep`
  answers 1 for a `(guest port, host port)` in the keep set that a restore or a
  JIT reset fills (Snapshots, below), else 0.
- Two queues sit between the CPU thread and the channel thread, so only
  the CPU thread touches guest memory. Each holds the limits' cap in bytes
  (16 MiB in the CLI, 4 MiB in the library). A guest packet enters the
  from-guest queue while the queue is under its cap; past it `_send`
  answers -EAGAIN and the kernel keeps the packet, so nothing is lost. The
  channel thread takes a guest packet only while the to-guest queue has
  room, since a packet may need an answer (an RST), and adds packets to it
  only while it is under its cap, so each queue passes its cap by one
  packet at most. With the to-guest queue full, the thread waits until the
  guest has taken it down to three quarters; meanwhile a connection's data
  waits in its pipe, and the control packets a connection owes wait as one
  flag each. Credit per connection is the normal flow control. -EAGAIN is
  the overload path: it stalls every guest connection at once, since the
  kernel has one send queue.
- Bit 6 of `wasm_host_irqs` is raised once for the packets queued since
  the kernel last took it, at the next `sched_yield` or `poll_oneoff`, and
  once after an -EAGAIN when the channel thread has taken the from-guest
  queue down to half, so that the kernel sends its held packets again.
  Packets the guest leaves queued do not raise it again, so the CPU does
  not spin while the kernel cannot take them. A raise ends the idle wait.
  `clock_time_get` raises an owed bit 6 too, since the kernel reads the
  clock at every slice end before it looks at its bits: a packet for a
  busy guest does not wait for the next yield. That costs one atomic load
  per clock read. `UNKERNEL_VSOCK_CLOCK_HOOK=0`, read when the options are
  made (`Vsock::with_env`, which the CLI and `Options::default()` call),
  turns that hook off; another value counts as unset.
- The channel thread (`chan`, one per machine with the device) starts with
  the machine, before the kernel file is read: forwards listen before the
  boot, and a connect made before the kernel's `init` waits in the queue.
  It runs a `mio` loop and owns, without locks, the vsock end with its
  connections, every kwtty session, the forwards' listeners and sockets,
  and the timers. It takes one guest packet at a time and hands its events
  to their sessions before the next. API calls reach it as requests in a
  queue of 1,024 (a caller past that waits for room), each with a one-shot
  result; a pipe that gets bytes or room marks its session, which the next
  turn serves.
- Six rules keep the threads apart. Only the CPU thread reads or writes
  guest memory or uses the kernel's Store. The channel thread never
  blocks: no file call, no embedder code, no wait for another thread, and
  a lock is held for one queue operation, never across a wake. Every queue
  between threads has a bound in bytes or in count. What crosses a thread
  is an owned copy. No code of the embedder runs on the CPU thread or the
  channel thread, except `out` and `log` (Limits, below) and the `Waker`
  of a poll front, which must be cheap and must not block. Every guest
  byte is parsed with checks: a packet or frame that does not parse resets
  its connection, or is dropped where the protocol says so; it is never a
  panic. The vsock end counts its violations and the device its dropped
  sends, in counts that stay inside the crate (`--stats` prints neither);
  a kwtty frame that does not parse ends its session with EPROTO and a
  reset, with no count. `vsockhost.rs` and `tty.rs` do no I/O (no
  sockets, threads or clock reads), so tests drive them with packets and
  frames.
- The vsock end (`vsockhost.rs`) is Node's `js/core/vsock.ts`, value by
  value. A packet shorter than 44 bytes, for another CID than 2, or whose
  length field is not its payload's is dropped and counted as a violation;
  a type other than STREAM gets an RST. The host listens on no port, so a
  guest connect to CID 2 gets an RST, as in `js/cli.ts`; so does a REQUEST
  past a listener's backlog or a connection cap. Each connection gives the
  guest 256 KiB of credit and sends CREDIT_UPDATE when the guest's view of
  the free space falls below half of the smaller of that and the guest's
  own buffer. Data past the credit, an unknown op or a RESPONSE nobody
  asked for resets the connection. Sending keeps to the guest's credit;
  without credit CREDIT_REQUEST goes out, and again every 500 ms. A
  payload is at most the guest's largest packet less the header, 65,536
  bytes at most and 16,384 before `init`. The guest's SHUTDOWN(SEND) is
  end of file, its SHUTDOWN(RCV) fails writes with EPIPE; once both
  directions are done the host sends SHUTDOWN(RCV|SEND) and waits 8 s for
  the guest's RST, then resets. A host connect takes a local port from
  49,152 up (a restored machine's from a random port at or above it) and
  waits for RESPONSE: an RST is ECONNREFUSED, no answer
  within its timeout ETIMEDOUT, the kernel's exit ECONNABORTED.
- A kwtty session (`tty.rs`, Node's `js/core/tty.ts`) is one vsock
  connection to kwtty's port 1022. While the guest answers its connect
  with an RST (kwtty is not up yet), it connects again every 100 ms; then
  it sends OPEN and waits for OPENED. The open timeout (30 s by default)
  covers both, and past it the call is ETIMEDOUT (`no terminal server on
  vsock port 1022 within N ms`). ERROR before OPENED is EREMOTE with the
  guest's text, and a program that could not start gets Node's `stage`
  (exec, chdir, user) and `guest_code` (ENOENT, EACCES, ...). OPEN's
  options, their order and their critical marks are Node's; a value kwtty
  would refuse is refused before anything is sent.
- On pipes (`exec`, `spawn`) DATA is stdout, STDERR stderr, EOF closes
  stdin and EXIT ends the session; host DATA frames hold at most 4,096
  bytes, and RESIZE and SIGNAL go after the input written before them.
  `exec` sends its input, then EOF, collects both streams under the output
  cap and waits for EXIT. A stream over the cap, a cancel or the run
  timeout drops what was collected and the input not sent yet, sends
  SIGNAL KILL, and fails with ENOBUFS, ABORTED or ETIMEDOUT. kwtty does
  not read its socket while the program's stdin is full, so that KILL may
  never be read: without EXIT within 2 s the session is hung up (kwtty
  sends SIGHUP to the program's process group), its connection is reset,
  and the call returns. An exec lost before EXIT is ECONNRESET.
- A pty (`spawn_pty`) carries DATA both ways, RESIZE, SIGNAL (kwtty's 30
  names, with or without `SIG`) and EXIT.
- CONNECT (`connect`, forwards): after OPENED the connection is a raw
  byte stream to the guest's 127.0.0.1:port, with half-closes both ways;
  bytes that came with OPENED are the stream's first. An ERROR that starts
  with `ECONNREFUSED:` is ECONNREFUSED, and a guest without the CONNECT
  feature is EPROTO. A close still sends what was written, for 8 s at
  most, then hangs up.
- DETACH and attach: a detachable pty (`PtyOptions::detachable`) sends
  DETACH with a random 128-bit id (from `getentropy`) and its timeout (the
  guest's 60 s by default); the id is kept only when OPENED has the DETACH
  feature bit. `attach(id)` sends ATTACH (critical) and, by default,
  REPLAY: the `Pty` it gives has the same pid and pts and first gets the
  session's last output (kwtty keeps 64 KiB). The connection that had the
  session is closed by the guest, and its `Pty` ends `End::Lost`. An
  unknown id, and a kwtty older than ATTACH, are ENOENT. kwtty detaches a
  session only when its connection is reset under it, which a snapshot
  restore does; `close()` and a drop are the host's close, which hangs a
  session up, a detachable one too.
- A session reads its connection only while its output pipes have room,
  so output nobody reads stalls the session: one session's output holds
  at most one pipe, the connection's credit, the parser's partial frame
  and one held payload (65,535 bytes at most). Read both streams, or
  discard one (`Command::discard_stdout`, `discard_stderr`). A session's
  end is set at EXIT: `wait()` returns then, and the output still in the
  pipes stays readable.
- A forward (`--forward`, `Options::vsock`'s `forwards`,
  `Machine::forward`) listens on a host address (127.0.0.1 in the CLI) on
  the channel thread, so a connection costs no thread. The forwards of the
  options listen before the kernel file is read, so a taken port ends the
  start at once with exit 1. Each connection it accepts opens a CONNECT
  session to the guest port, with its 30 s of tries while kwtty is not
  up; then a side is read only while the other side's pipe has room, and
  half-closes pass through both ways. A CONNECT that fails logs and resets
  the client (`SO_LINGER` 0); a guest reset resets the client after the
  bytes already in its pipe; a client's reset or socket error resets the
  guest side. A client that ends its sending side before the guest
  answers, having sent nothing, is a client that left: it is reset. Past
  the limits' `forward_conns` a connection is reset, with one log line
  per forward. Forwards work with `--no-net`: they do not use the network
  device.
- Every handle is a blocking front over a core that never blocks: a
  one-shot result that the channel thread completes, or a bounded pipe
  with a condition variable. `Process` has the shape of
  `std::process::Child` and `GuestStream` that of `std::net::TcpStream`
  (read and write timeouts, `shutdown`, `try_clone`); `StreamReader` and
  `StreamWriter` are std's `Read` and `Write`. No call holds a thread
  other than the caller's. Four handles also have a poll front for a caller
  that must not hold a thread at all (an async runtime's task):
  `StreamReader::poll_read(cx, buf)` (`Ready(Ok(0))` at the end),
  `StreamWriter::poll_write(cx, buf)`, `Process::poll_wait(cx)` and
  `Machine::poll_wait(cx)`. Each
  looks with the `try_` call and, when that has nothing yet, arms the
  handle's wake slot with the context's waker and looks once more before
  it answers `Pending` (a wake hook fires only on an edge, so the second
  look closes the race). One poller per handle for the first three: a new
  poll replaces the waker. `Machine::poll_wait` instead keeps every
  distinct waker until the exit and wakes them all then, so any number of
  tasks may poll; a task that gives up leaves its waker (and its task's
  memory) until the exit, so poll it from one long-lived task, not a fresh
  task per try. The set timeout does not apply to a poll (the caller has its own
  deadline), and `poll_wait` leaves stdin open, where `wait` closes it first,
  so the caller drops or closes `stdin` when the input is done. A poll read
  fills the caller's buffer from the pipe without an allocation
  (`PipeRx::try_read_into`); a failed end maps to an `io::Error` as in the
  blocking front, and a lost session is `End::Lost` as `wait` has it. A dropped reader discards the rest of its
  stream, so `wait()` still returns; a dropped writer ends the input (end
  of file). A dropped `Process` or `Pty` hangs its session up, and the
  last `GuestStream` clone's drop closes the stream. A dropped `Forward`
  goes on until `Machine::join` returns; `close()` stops its accepting, and the
  connections it has go on. Dropping the last `Machine` clone stops the
  machine (code 1, `the last machine handle was dropped`) without waiting;
  no part of the machine holds a `Machine`, so an embedder that wants it
  to run on keeps a clone. A callback the machine keeps (a host command's
  handler, a route handler, a name policy's `decide`, a mounted `Fs`, the
  `out` and `log` writers) must hold a `WeakMachine` (`Machine::downgrade`,
  `upgrade`), not a clone: a
  clone there keeps the machine, its threads and its memory, after the
  embedder's last handle is gone, and nothing reports it. A `Control` is
  one machine's (its stop, input, wake flags and snapshot slot): a start
  with one that another start took is refused with exit 1 `this Control
  already ran a machine` (`StartErrorKind::ControlUsed`), and one stopped
  before any start gives that stop without reading the kernel (`Stopped`).
  Without the device every call answers ENODEV.

- 9p (`--mount`, `Machine::mount`, `Vsock::mounts`) serves an `Fs` to the
  guest over vsock port 564, 9P2000.L, one connection per mount. The
  server (`p9.rs`) is Node's `js/core/9p.ts` request by request, in three
  steps. Plan runs on the channel thread: it parses with checks, looks up
  the fids and applies the read-only rule, and answers at once or builds
  a `Job` with owned paths and clones of the open files. Work runs on a
  worker and only calls the backend: it also reads `caps()`, fills a
  missing time in a getattr and in a setattr with "now", and catches a
  panic (EIO, logged). Commit runs on the channel thread: it changes the
  fids, unless the request was flushed, and encodes the reply. Fids
  follow a rename even when the request was flushed, as in Node. The
  channel thread never calls a backend, never reads the wall clock for a
  reply, and never drops an `Arc<dyn Fs>` or `Arc<dyn FsFile>` that could
  be the last one: those go to the `Closer`.
- Rules of Node's server that hold: a message is parsed with checks and a
  frame over msize resets the connection (msize is at most 131,072 and
  at least 4,096); 16 requests hold a window slot and 16 more wait
  parsed; a Tflush answers at once; writes, truncation, fsync, setattr
  and clunk of one fid run in order; a remove or rename runs alone
  among the path requests; a request that gets no answer from the
  backend within the mount's request timeout (30 s) is answered
  ETIMEDOUT with a log line and its late result is let go; a fid whose
  path, or a directory above it, the guest removed or replaced answers
  ESTALE; a walk stops at the names one reply can hold; a read or a
  readdir is cut to msize less the header and never splits an entry;
  qid.path is the backend's (dev, ino), else a hash of the path, and the
  export root's is always the hash (upstream 7cd65ac): Linux keeps a
  mount's root inode, so a guest restored onto another folder keeps it.
- What the server bounds that Node does not: at most 32 jobs per
  connection on workers (flushed ones count until they return), so a hung
  backend and repeated flushes cannot grow a queue; reading stops while
  32 replies wait for vsock credit; and the fid, open-file and fid-byte
  caps of the limits table (ENFILE and EMFILE). The fid bytes count each
  fid's path and directory ids and each listing a readdir at offset 0
  keeps: past the cap the oldest listings are dropped (the newest stays
  whatever its size), a later readdir past offset 0 reads the directory
  again as Node does for a fid without one, and a walk to a new fid
  answers ENFILE, as does a rename or Tlcreate that would grow the fids'
  paths past it (before the backend runs). A listing read to its end is
  dropped at once.
- The workers (`fswork.rs`): up to 4 threads per mount, named after it
  (`fs1`), started when a job finds no idle one; the backend's calls of
  one mount run four at a time. When a mount ends, its pool finishes the
  call each worker is in, drops the queued jobs without running them
  and ends; with no worker alive (none could start) the queued jobs go
  to the `Closer`. The `Closer` (`fs-close`, started by the first mount)
  drops the released files, runs `Fs::close` once when the last mount of
  the file system is gone, then drops the `Fs`, each step with its panic
  caught and logged. A call that has not returned 2 s after its mount
  ended is left running, with one log line; `unmount` and the machine's
  end do not wait for it.
- `Fs` and `FsFile` (`fs.rs`) are what a backend implements: path
  calls on `Fs` (getattr, readdir, open, create, mkdir, symlink,
  readlink, remove, rename, link, setattr, statfs, close) and file calls
  on `FsFile` (read, write, getattr, setattr, fsync). A call a backend
  does not have keeps the default answer (`link` is EPERM). `FsFile::caps`
  says which of write, getattr and setattr a file has, since a Rust trait
  cannot say a method is missing as a JavaScript object can. Backends:
  `MemFs`, which stamps times at each change as Node's `Date.now()` does,
  and `HostDir`. A backend's `Drop` is Node's `FsFile.close`.
- `HostDir` opens the folder once and never leaves its handle. Every path
  starts there: on Linux one `openat2` with `RESOLVE_BENEATH` and
  `RESOLVE_NO_SYMLINKS`, else (and always on macOS) a walk of one
  `openat` per name with `O_NOFOLLOW`, using `O_PATH` (Linux) or
  `O_SEARCH` (macOS) so that a directory with search but no read
  permission is walked, as on Node. A symlink on the way answers ESTALE
  ("a directory on its path is no longer one"), also when the swap comes
  from a second mount of the same folder. The call itself is one `*at`
  call on the last directory's handle and name that never follows the
  name. A file opens with `O_NOFOLLOW | O_NONBLOCK` and must be regular
  (a FIFO or socket is EPERM). A hard link checks both parents beneath
  the folder and that the source is a regular file, calls `linkat`
  without following, and undoes the link (EPERM) when the new name is
  not the checked (dev, ino); it needs no swap lock. A directory lists
  in byte order and leaves out names that are not UTF-8. The
  owner shown is uid and gid 1000. A mode from the guest (create, mkdir,
  setattr) loses its setuid and setgid bits, so the guest cannot plant a
  set-id program owned by the host account. `HostDir::new` fails when the
  folder is missing or is not a folder.
- Mounts (`mounts.rs`, `Machine::mount`, `Machine::mounts`): the table
  serves the `Fs` as a 9p mount named `fsN` and runs
  `/usr/bin/kwbox 9p fsN PATH [ro]` as root through exec on pipes
  (output cap 64 KiB). The guest's kw9p connects to port 564 and mounts;
  the mount is done when kw9p exits 0 and the guest's 9p connection is
  attached. The whole run has a deadline (30 s, 120 s for a boot mount;
  `MountOptions::timeout`), which sends a kill and fails the mount at
  once, with Node's texts ("no answer from the guest's kwtty", "did not
  finish within N ms (it was killed)"). A mount path is checked as
  Node's: absolute, normalized, no `..`, not the root; a path mounted
  already is EBUSY. `Mount::unmount` runs `umount` the same way, then
  waits up to 2 s for the guest to close its 9p connection and removes the
  export. A guest that unmounts by hand ends the handle (`mounted()` is
  false, `unmount()` returns Ok) and the path can be mounted again.
- Boot mounts (`Vsock::mounts`, `--mount`) start with the machine and are
  gated: exec, spawn and connect, and so forwards too, wait until every
  boot mount has finished, and fail with its error if one failed (the
  first by mount order). ATTACH is not held. A cancel, the machine's end
  and an `unmount` of a boot mount still mounting open the gate. A boot
  mount that fails logs `[host] mount PATH: why`, and the later calls run.
- Log lines, on stderr: Node's `[9p] NAME: WHAT: ERR` for a backend error
  that is reported, `[9p] NAME: WHAT: panic: MSG`, `[9p] NAME: a 9p
  message of N bytes (at most M); resetting`, `[9p] NAME: WHAT: the
  handler did not answer within N ms; the guest gets ETIMEDOUT`,
  `[9p] attach to a file system that is not served` and `[9p] NAME:
  attach from a second connection refused`; this host's `[9p] NAME: a
  backend call has not returned 2 s after its export ended; left
  running`, `[9p] close: ...` (a panic in a drop) and `[9p] cannot start
  the thread fs-close: ERR`; and `[host] mount PATH: ...` and `[host]
  PATH was unmounted in the guest`.
- Limits of 9p:
  - The Linux half of `HostDir`'s tests (`openat2`, `O_PATH` with
    `fchmodat`, the FIFO and a real name that is not UTF-8) runs on Linux
    only; on macOS both ways of the tests are the walk.

- kwshm (`--shm`, `Options::shm`, `Shm`) needs no vsock. Without the
  device (`Options::shm` None) the five `wasm_driver_shm_*` imports answer
  ENODEV and every shm call fails with ENODEV. The CLI's device does
  nothing by itself: it is there for guest programs that export files
  (kwtest checks it) and for `Machine`'s shm calls.
- A shm call (`Machine::shm_open`, `shm_create`, `shm_open_id`) queues a
  280-byte request (open, create, refresh, check, close). Bit 7 of
  `wasm_host_irqs` is raised at the CPU thread's next place for it
  (`sched_yield`, `poll_oneoff`, and `clock_time_get` with the clock hook,
  which `UNKERNEL_VSOCK_CLOCK_HOOK=0` turns off for both devices); the
  kernel's work item takes the request through `_request` and answers
  through `_reply`. `read` and `write` of a `ShmFile` are copy jobs that the
  CPU thread runs at the same places, one copy across the export's page
  runs per job, while the caller waits: the pages are kernel memory, which
  only the CPU thread touches.
- Requests and copy jobs share one queue of `Shm.requests` entries (1,024
  in the CLI, 64 in the library). A caller waits for room and then for the
  answer, together at most `Shm.timeout` (10 s, one per machine), then gets
  ETIMEDOUT. Each export has a serial. A refresh of an export keeps its
  serial, and a new export that takes a kernel id gets a new one, so a
  handle never reads the export that took its id; a copy queued before a
  detach fails (ENOENT or EBADF) and touches no page. A page list is
  checked (inside memory, aligned, long enough for the size); one that
  fails keeps its export as a broken one, whose reads and writes are EIO,
  with one log line per attach. The host keeps up to 4,096 exports (the
  kernel's cap); one more is ignored and logged once.
- An OPEN or CREATE that timed out and is answered later gets a CLOSE
  queued, so the export is not held for nobody; those CLOSEs are bounded by
  `Shm.requests` (the oldest is dropped with a log line). A dropped
  `ShmFile` of a host export closes it for every handle of it (they end
  `Released`); a dropped guest-export handle ends only itself. The machine's
  end fails what waits with ECONNABORTED, ends every handle (`Exit`), and
  later calls fail with the bare text `the kernel exited`. There is no
  `views()` and no `readSync()`: reads are copies.
- The raw vsock API (`Machine::vsock_listen`, `vsock_connect`,
  `vsock_stats`, `guest_cid`) has Node's `vm.vsock` without a callback on
  `listen`. A `VsockListener` is `accept` and `accept_timeout`;
  `accept_timeout` is ETIMEDOUT when nothing came and `Ok(None)` when the
  listener or the machine ended. An accept that gives up as a connection
  arrives hands it back: the listener holds one such connection, and the
  next accept takes it first, so none is lost or reset. A `VsockStream` has
  the shape of `std::net::TcpStream` (read and write timeouts, `shutdown`,
  `reset`, `try_clone`, `wait_closed`), and a drop of the last clone
  closes. Each connection has two pipes of `limits.pipe`; the loop stops
  reading the connection while its pipe is full, so the guest's credit
  stalls. A raw listener may take port 564, 1020 or 1021 when nobody has.
  At the machine's end every stream fails with `ConnectionAborted`
  (`vsock: the kernel exited`), accepts return `None`, and `vsock_stats`
  gives the last counts.
- A service listens on a port with a sink (`ChanLoop::serve_port`): a
  function of this crate that runs on the loop for each connection, takes
  its parts and hands them to a thread of the service's own. Embedder code
  never runs there; the commands and the WASI server are the two services.
- Host commands (`Machine::add_command`, `remove_command`, `commands`,
  `Vsock::commands` for those present at boot). A name is 1 to 64 of
  letters, digits and `. _ + -`, not starting with `.` or `-`, not `kwcmd`
  or `kwbox`. Adding or removing one runs `kwbox cmd sync NAME...` as root
  through exec on the whole-run deadline of `guestrun.rs` (30 s by
  default, 120 s at boot), one sync at a time; a failed sync is `EREMOTE`
  with kwcmd's text. Boot commands gate exec, spawn and connect after the
  boot mounts' gate: the held calls wait for the mounts, then for the
  commands, and a mount failure is the one they hear.
- A guest process that runs the name connects to port 1020 and sends ARG
  and ENV frames and START. A name the host lacks gets ERROR (`the host
  does not provide this command`; the guest exits 127). Each run has a
  thread of its own (`cmd-N`, 2 MiB of stack), since a handler is the
  embedder's blocking code, and the channel thread never runs it. Past
  `commands_running` the guest gets ERROR and no thread starts. Every frame
  before START (ARG, ENV, and those skipped) counts its payload plus one
  byte against `command_args`, so a flood of empty frames is bounded. The
  handler gets the name, arguments,
  environment, working directory, pid, uid, gid, which of its stdio are
  terminals, the size, `stdin` as a blocking reader, `stdout` and `stderr`
  as blocking writers, and a flag that the guest process is gone. Each read
  of `stdin` sends one STDIN frame and waits for one DATA or EOF; output
  frames hold at most 16,384 bytes. A status ends the process; bytes with
  status 0 go to stdout; a signal name kills it; an error text goes to the
  guest's stderr as `NAME: text` with exit 1. A handler's panic is caught
  on its thread and is an error. Once the guest process is gone (killed,
  Ctrl-C, a closed pipe, the machine's end) the handler's reads and writes
  fail with `BrokenPipe`; its thread ends when the handler returns. A
  handler is never dropped on the channel thread: the last `Arc` goes to
  the `Closer`. A guest process that connects and stays silent holds its
  command thread until its connection or the machine ends, within the
  cap of `commands_running` runs.
- WASI programs (`--wasi`, `Vsock::wasi`, `Machine::serve_wasi`) listen on
  port 1021. A program's WASI calls reach the guest, not the host:

  | Calls | Answered by |
  | --- | --- |
  | `args_*`, `environ_*`, `fd_prestat_get`, `fd_prestat_dir_name` | the host, from kwwasi's START frame |
  | `clock_time_get`, `clock_res_get` | the host: the guest's realtime and monotonic clocks as offsets from the host's clock read at START; the CPU clocks count from the run's start (Node's `cpu0`): the thread's own, and for the process clock of a threaded program its threads' summed |
  | `random_get` | the host's random source |
  | `sched_yield`, `fd_advise` (success), `proc_raise` (ENOSYS), `proc_exit` | the host |
  | `poll_oneoff` with clocks only | the host sleeps |
  | every file, directory, socket and descriptor call, `poll_oneoff` with descriptors, `thread-spawn` | kwwasi in the guest: one request and one reply each, with that guest process's descriptors, working directory and credentials |

  No call reaches the host's files or sockets. `wasi_unstable` (preview 0)
  gets the same calls, adapted. A module that imports anything else, has no
  `_start`, has a 64-bit memory, defines a shared memory of its own or
  exports no memory (`exports no memory`) is refused with EXIT 126. A
  non-shared `env.memory` import gets a memory made from the import's
  limits, as Node's `run`. A reply longer than its request can produce
  resets the connection.
- START gives the version (3), arguments, environment, preopens, the
  module's identity and two clock readings. The module is sent only when
  the host lacks it. The cache keeps compiled modules by the SHA-256 of
  their bytes (`cache_count` modules and `cache_bytes` of module files, the
  least recently used dropped first, the newest kept alone), and
  settled identities (`identities`) map to them; both are for one machine.
  An upload that is cut short releases its identity; a second run of the
  same file that waited for it then gets the module sent to it. Modules
  are compiled by Cranelift at their first run in the machine, on the
  program's own thread (no disk cache, no pool of idle threads).
- A program runs on a thread of its own (`wasi-N`, 4 MiB of stack) with its
  own Store on a second Engine, which has epoch interruption on. When
  kwwasi's connection ends first (killed in the guest, the machine ended),
  the host sets the program's kill flag and bumps the epoch; the Store's
  deadline callback sees the flag and traps, also in the middle of a
  computation. Every WASI import checks the flag first, and a program that
  waits for a reply is woken with it. A `wasi-tick` thread bumps the
  epoch every 20 ms while any program runs: wasmtime re-arms the deadline
  as the current epoch plus one, so one bump can be lost when two programs
  are killed together, and the ticker bounds a kill's delay to a tick. Any
  end of a killed program counts as a kill, never as an exit or a failure.
- wasi-threads are on with `--wasi` (`WasiOptions::threads`; off in the
  library's closed preset, where a program that asks for them is refused
  with 126). Each wasm thread is a program thread of its own, with its
  own Store, on the program's one shared memory and its own kwwasi
  connection (a THREAD frame with the program's token); programs never share
  a memory. wasmtime cannot end from outside a thread parked in
  `memory.atomic.wait` with no timeout, so a kill sets the flag, bumps the
  epoch, and sweeps `atomic_notify` over every 4-aligned address below the
  memory's current size, pass after pass, until every thread has ended or
  5 s have passed. One pass costs about 1.3 ms per MiB: above about 750 MiB
  one pass takes over a second, and a 4 GiB memory cannot be swept in 5 s.
  A hostile program can chain waits and outlive the budget. A thread still
  parked after 5 s is left running: counted in `WasiStats::stuck` (threads
  left running now, not a total), logged once, and it keeps its Store, the
  program's memory, its program-thread slot and the ticker until it ends.
- Caps: `max_module` (a larger module gets EXIT 126), `program_threads`
  (wasi-threads count too; past it kwwasi gets EXIT 126 `the host runs its
  limit of N program threads` and no thread starts), the cache's
  counts, and the `limits.pipe` pipes of each connection. A program's memory has no cap beyond wasm32's 4 GiB; the closed preset
  bounds how many programs run. A request or reply pointer outside the
  program's memory is EFAULT. A thread that fails sends 134. The server is
  `Machine::serve_wasi` (EADDRINUSE when the port is taken, ECONNABORTED
  after the end); `WasiServer::stats` has started, running, threads, failed,
  `stuck` and the cache's counts, and the CLI keeps no handle, so it prints
  none.
- `fetch` (`Machine::fetch`, `fetch_over`) is Node's `fetchOver`: HTTP/1.1,
  one request per connection, through `Machine::connect` to the URL's port
  in the guest. The status line plus headers, interim responses included,
  may hold at most `HTTP_MAX_HEADER_BYTES` (65,536) bytes; chunked,
  `Content-Length` and until-close bodies are read as the caller reads, and
  `FetchResponse::bytes` is capped at `exec_output`. A response header value
  is trimmed of tab, LF, CR and space, and one that still holds a NUL, CR or
  LF fails the fetch, as Node's `Headers` does. A `Reader` request body
  is pumped by a thread `fetch-body`; a byte body is sent by the caller's
  thread inside its reads. The open timeout and the cancel token are
  those of the request's `ConnectOptions`; there is no total time. After the machine's end or a
  cancel a body read fails at once, never hangs.

`ChannelLimits` holds the guest channel's bounds. The CLI uses
`ChannelLimits::open()`: Node's value where Node has one, else one that no
ordinary use reaches. `Options::default()` (and `ChannelLimits::default()`)
uses `ChannelLimits::closed()`, for a server that runs many machines.

| Field | What it bounds | `open()` (CLI) | `closed()` (library) |
| --- | --- | --- | --- |
| `vsock_buffer` | The credit each connection gives the guest | 256 KiB (Node's) | 256 KiB |
| `backlog` | Connections that wait for `accept` on a listener | 128 (Node's) | 16 |
| `conns_per_listener` | Open connections of one host port | 1,024 | 64 |
| `conns` | Every vsock connection | 1,024 | 256 |
| `to_guest_queue` | Bytes queued for the guest | 16 MiB | 4 MiB |
| `from_guest_queue` | Bytes from the guest not handled yet | 16 MiB | 4 MiB |
| `pipe` | Bytes per stream direction | 256 KiB | 256 KiB |
| `exec_output` | Bytes of stdout and of stderr each, for `exec` and `wait_with_output` | 64 MiB (Node's) | 1 MiB |
| `forward_conns` | TCP connections per forward | 256 | 64 |
| `mounts` | Mounts at once, those still mounting or unmounting too (past it EBUSY) | no cap | 16 |
| `p9_fids` | Fids per mount (past it ENFILE) | no cap | 1,048,576 |
| `p9_open_files` | Open files per mount (past it EMFILE) | no cap | 1,024 |
| `p9_fid_bytes` | Bytes of a mount's fid paths and cached listings (past it the oldest listings go and a walk gets ENFILE) | no cap | 128 MiB |
| `commands_running` | Host command runs at once (past it the guest gets ERROR) | 256 | 16 |
| `command_args` | Bytes of one run's arguments and environment together | 16 MiB | 2 MiB |

Past a connection cap the guest's REQUEST gets an RST and a host connect
fails with ENOBUFS; a forward resets a TCP connection past its cap. A queue
cap delays and never drops. The values are clamped where the code needs
it: the credit to 4 KiB to 2^31 - 1 bytes (as Node), each queue to at
least four of the kernel's largest packets, each pipe to at least 128 KiB;
a count of 0 refuses everything it counts. In the closed preset the fid
bytes bind before the fid count: a fid costs its path plus 24 bytes per
directory on it, so 128 MiB holds about 390K to 730K cached dentries 5 to
10 levels deep, not 1,048,576.

kwshm and the WASI server have options of their own, since neither needs
the other's device: `Shm::cli()` and `Shm::closed()`, and
`WasiOptions::open()` and `WasiOptions::closed()`.

| Field | What it bounds | CLI | library |
| --- | --- | --- | --- |
| `Shm.requests` | Requests and copy jobs that wait for the CPU thread, together | 1,024 | 64 |
| `Shm.timeout` | A call's wait for room and then for the kernel's answer | 10 s | 10 s |
| `WasiOptions.max_module` | The largest module taken (past it EXIT 126) | 256 MiB | 64 MiB |
| `WasiOptions.cache_count` | Compiled modules kept | 16 | 4 |
| `WasiOptions.cache_bytes` | Module files kept (the newest stays alone) | 512 MiB | 128 MiB |
| `WasiOptions.identities` | File identities remembered | 256 | 256 |
| `WasiOptions.program_threads` | Program threads at once, wasi-threads included | 256 | 16 |
| `WasiOptions.threads` | wasi-threads | on | off |

- At the machine's end the exit is told first (`Machine::wait` returns,
  the `Control` is stopped), as Node's `exited` settles before vsock and
  shm close: a guest channel call that the end aborts finds the exit
  already there. A snapshot CPU 0 had raised fails with `Ended` when CPU 0
  ends, before the other CPUs end and the exit is told (up to 2 s), so its
  caller may not see the exit yet. Then the channel thread shuts, shm
  closes and the `--stats` lines are logged; `Machine::join` (and `stop`)
  returns after that. A panic in the `[host] fatal:` line before the exit
  is told still tells it, with 255 `host panic: TEXT` unless a stop or an
  exit came first. The channel thread shuts in this order. Every session ends as the kernel's exit says: one
  still opening fails with ECONNABORTED, an open one ends `End::Lost`,
  and an exec whose OPEN went out returns ECONNRESET, since kwtty sends
  OPENED only after the program started, which may end the kernel first
  (`poweroff -f`); input writers and a `GuestStream`'s reads fail with
  `ConnectionAborted`, other output ends with end of file.
  Every forward's sockets are reset and its listener is closed. Every
  vsock connection ends with ECONNABORTED. The requests that wait are
  dropped and later ones refused, so their calls return at once with
  ECONNABORTED (`ConnectionAborted` for `forward`). Both queues are
  emptied. The stop waits up to 2 s for the thread, else leaves it
  running with one log line.
- Log lines, on stderr: Node's `[vsock] port L<-R: what; resetting` (data
  past the credit, an unknown op, a RESPONSE nobody asked for),
  `[host] forwarding 127.0.0.1:H to the guest's 127.0.0.1:G` for each
  forward of the options, and `[host] forward to guest port G: why` for a
  CONNECT that failed (the guest's bytes escaped as `\xNN`); this host's
  `[host] forward to guest port G: more than N connections; resetting new
  ones` (once per forward), `[host] forward to guest port G: accept: why`
  (once per forward; the listener tries again every 100 ms),
  `[host] vsock: poll failed: why` and `[host] vsock: the channel thread
  did not stop within 2 s; left running`. A start that fails ends with `command name "NAME": ...` (a
  boot command's name that is not valid, as Node's `CommandError`),
  `cannot forward ADDR to guest port G: why` or `cannot start the guest
  channel: why` (exit 1).
- Log lines of the services, on stderr: `[host] command NAME failed: ERR`
  (a handler's error or panic; the guest's bytes escaped as `\xNN`),
  `[host] host commands: ...` (a sync that failed), `[host] shm: ...` (a
  bad page list, a request buffer outside memory, an export past the 4,096,
  late CLOSEs dropped), and `[wasi] ...`:
  `bad first frame`, `bad START frame: WHY`, `NAME: ...; connection reset`,
  `cannot start a thread: ERR`, `wasi_snapshot_preview1.NAME is not
  implemented (ENOSYS)` (once per import and program),
  `NAME: kwwasi went away; worker terminated` (`workers` for a program
  with threads; once, when kwwasi's connection ends while it runs),
  `NAME: N threads did not end 5 s after the kill; left running` ("1
  thread" for one) and `a thread of no running program; connection reset`.
  A refused module's text goes to the guest as `kwwasi: NAME: TEXT` with
  EXIT 126 (a trap is 134).
- `--stats` with the device adds a line after the network line:
  `[host] vsock: T packets out, R packets in, E refused, C connections`. T
  counts the packets of the guest's sends that the queue took, R the
  packets the guest took, E the sends answered -EAGAIN, C the connections
  the host accepted or made.
- **The default user.** The distro images have an account `user`, which
  `exec`, `spawn` and `spawn_pty` with no user ask kwtty for (OPEN with the
  user `user` and without `O_CRITICAL`; Node's rule). A machine that booted
  or restored with a distro and has vsock keeps a `DefaultUser`: while it
  is not settled, an answer `kwtty: no user user` (`SessionError` EREMOTE)
  logs once `[host] distro: the image has no account "user", so exec() and
  spawn() run programs as root; pass user: "root" to run as root without
  this warning, or add the account to the image`, then opens again as root
  with the open timeout's remainder; a success settles it too. `connect`
  and `attach` are not checked (Node). The check runs on the caller's
  thread, never on a CPU or channel thread (N6; `settled` is one atomic).
- The guest WebSocket client, `Machine::websocket(url, &WebSocketOptions) ->
  Result<GuestWebSocket, WebSocketError>`, is Node's `websocketOver`
  (`js/core/ws.ts`, which Node's SDK has but its CLI does not use) over
  `Machine::connect` to the URL's port (80 when it has none); only `ws:` and
  `http:` URLs, the host goes only into the Host header, and a URL with
  credentials is refused (Node drops them). `GuestWebSocket` is
  `Clone + Send + Sync`: `protocol()`, `recv() -> Option<WsMessage>` (None
  once closed), `send(&WsMessage) -> bool` (false when ignored because the
  socket is closing or closed, or when the write failed, which closes with
  1006), `close(code, reason)`, `closed()` and `closed_timeout(d)`;
  dropping the last clone closes as Node's cancel does. The options have the
  subprotocols, more headers, `max_message` (64 MiB; a larger message fails
  with 1009), `close_timeout` (5 s) and a cancel token. The codec is
  its own (about 350 lines of Node's semantics: reads pulled by the reader
  so vsock credit follows it, one write per frame, Node's close codes and
  texts), with tungstenite's key and accept functions and masks from
  `entropy.rs`. N4: each frame is written whole
  under the writer lock; one reader at a time under the reader lock (a ping
  read is answered under the writer lock); `close()` sends the close frame
  and hands the drain to a short-lived `ws-close` thread that reads until
  the server's close or `close_timeout`, so `close()` may wait up to
  `close_timeout` for a send mid-frame. A JIT reset keeps the connection (it
  is in the keep set); a restore resets it, as Node. Header checks follow
  fetch's rules; an abort reads `websocketOver: the request was aborted`
  (own text).
- Limits:
  - `out` and `log` (of `Machine::start` and `run`) are called on the
    machine's threads: the CPU thread writes the console and log lines of
    its own (the JIT's, at `sched_yield` and `poll_oneoff`), and the
    channel and network threads write theirs; `log` also gets the
    distro's missing-account warning on the thread of the `exec` or
    `spawn` that met it. A writer that blocks stalls the guest's CPU or
    the channel, as a slow terminal stalls the CLI. A bounded queue to a
    writer thread, for an embedder whose writers block, is not built yet.
  - A SIGNAL goes behind the input written before it, and kwtty does not
    read its socket while the program's stdin is full, so a program that
    does not read its input may never get a `kill`. `close()` or a drop
    ends it with a hangup; `exec` hangs up by itself 2 s after its kill.
    A guest program that ignores SIGHUP as well lives on in the guest;
    the host's side is reset and keeps nothing.
  - A command handler that never returns holds its thread until it does;
    `stop()` and the machine's end complete anyway, and its later writes
    fail. The same holds for a `fetch` body thread whose `Reader` blocks.
  - A WASI program's module is compiled on the program thread's 4 MiB
    stack; only small modules are tested. A waiter on a module another
    connection is still sending has no timeout of its own: it holds a
    program thread until that upload ends or its own connection does. The last
    `Arc` of the WASI core (the Engine and the compiled modules) may drop on
    the loop thread after the machine ends.
  - A wasi-thread that ends its program (`proc_exit` or a trap) while the
    main thread is blocked in a write to a kwwasi that does not read waits
    on the main stream's lock, and the other threads' resets and the
    reaper wait behind it, until kwwasi reads or its connection ends.
  - kwtty detaches a session only when its connection is reset, which a
    snapshot restore does; `attach` also takes over sessions that are
    still attached.

## Differences from `js/cli.ts`

- `--mem` defaults to 512 (2048 in `js/cli.ts`).
- A flag the host lacks, a bad value or a flag given twice is refused
  with one line and exit 255.
- `--zram[=MiB]` and `--zswap[=MiB]` take a decimal number of 1 or more,
  floored (`--zram=1.9` is 1); `js/cli.ts` takes whatever `Number()` reads,
  such as `0x10`, `Infinity` or a leading space, which are refused here, and
  a very large value saturates here where Node passes it on. Both given is
  refused, as there, and so is a flag given twice.
- `--input-delay` without `--input`, `--data ""` and `--distro ""` are
  refused (255); `js/cli.ts` ignores them.
- More than 16 disks are refused (255, our own text); `js/cli.ts` refuses
  them too (17d2448, 50d0506): exit 1 and `[host] boot failed: BootError:
  disks: N disks[ (the distro image included)], and the kernel takes at most
  16`.
- SIGHUP, SIGINT, SIGQUIT and SIGTERM end the machine with 129, 130, 131
  and 143.
- The source checkout is the current directory, also for
  `--initrd NAME`; a kernel without a bundled initramfs needs `--initrd`.
- No first line `[host] kernel <bundle>, initrd bundled, distro ...`
  (js/cli.ts:476).
- Outside a checkout, without a bundle in the current directory, the
  default kernel is the release's `unkernel-up.wasm`, checked against
  `page.json`; `js/cli.ts` uses its package's bundle.
- The release is `UNKERNEL_RELEASE_URL`, else the build's tag, else
  `latest`, looked up once into `<cache>/latest`; `js/cli.ts` uses its
  package's version. A build pins its release with
  `UNKERNEL_RELEASE_TAG` at build time; without it the first run pins
  the release that is `latest` then.
- The cache's folders and files must be ours or root's (the temporary
  folder ours) and not writable by the group or others: such a folder is
  refused, also one that `js/cli.ts` made under umask 002, and such a
  file is downloaded again; `js/cli.ts` only asks whether it can write
  there. A folder or file that others can change could hand the host
  another image.
- A home cache that is there is read first when it passes the checks
  above, also when this run cannot write it: a file it holds that checks
  is used, offline too, and a file it lacks is downloaded to the
  temporary folder, which later runs read after the home cache. One
  that fails the checks ends the run. `js/cli.ts` takes the temporary
  folder alone whenever it cannot write the home cache, so it downloads
  again what a read-only cache of root's holds, and it uses a cache it
  can write whatever its mode. So a refused cache is reported rather
  than downloaded around.
- A record of a check that is a symlink or that the group or others can
  write is ignored (the image is hashed once more and the record written
  again), since it could vouch for an image it never checked;
  `js/cli.ts` reads any record.
- The default kernel's `page.json` follows the rule of `distros.json`
  (kept for a versioned release, read on every run for a URL release,
  which can change either); `js/cli.ts` fetches no kernel.
- The temporary directory is the standard library's: `TMPDIR`, else
  `/tmp` (on macOS the user's temporary folder); `js/cli.ts` also reads
  `TMP` and `TEMP` before `/tmp`. A relative `TMPDIR` gives `/tmp`, since
  a folder relative to wherever the host is started would move;
  `js/cli.ts` uses it as it is.
- `HOME` unset or relative, without an absolute `XDG_CACHE_HOME`: this
  host has no home cache and uses the temporary folder; `js/cli.ts`
  takes the home of the user database (`os.homedir()`) or the relative
  path.
- The temporary folder is named by the effective uid,
  `unkernel-cache-<euid>`; `js/cli.ts` names it by `process.getuid()`,
  the real one.
- A versioned release whose cached index lists a file that is missing
  or fails its check reads the index from the release again before the
  download (`release_file`); `js/cli.ts` downloads straight from the
  cached index.
- A download's part file is `FILE.part-<pid>-<nonce>` (16 hex digits),
  locked while it is written, and a leftover is removed when nobody holds
  its lock; `js/cli.ts` writes `FILE.tmp-<pid>-<8 hex>` with no lock and
  removes no leftovers. Its leftovers of an index or a record (and the
  `FILE.part-<pid>` of its older versions) are removed here only when
  their pid is gone from this host's pid namespace (a Node run in another
  container on the same cache can still lose such a file, which it takes
  as not written).
- An index with a negative or fractional size, or over 1 MiB, is
  refused, and a download that sends more than the listed size is cut at
  once.
- A download shows no progress: one `[host] downloaded ...` line after
  it, and `[host] release ...` names the release.
- TLS trusts the bundled Mozilla roots only, with no system store and no
  proxy: a mirror, an HTTPS disk or a `wss://` Wisp server behind a
  private CA cannot be used.
- The lookup messages of the default kernel are this host's, and the
  no-erofs warning starts `[host] distro NAME:`.
- No `[host] distro: FILE is /dev/wda (...)` line.
- HTTP connects and reads time out after 30 s; an open has no total
  bound, so a server that trickles holds the boot.
- A header prefetch over 64 MiB is not fetched, and a reply with a
  `Content-Encoding` other than `identity` is refused; `js/cli.ts`
  checks neither.
- A read that starts a warm set makes no request of its own: it waits
  for the set's first 4 MiB piece.
- A warm set that is a whole image of 4 MiB at most, without a prefetch,
  is a range from chunk 1; `js/cli.ts` sends a plain GET.
- The overlay never reads the base for a write; `js/cli.ts` reads the
  base block first. The guest sees the same bytes.
- Requests are checked more strictly (segments, whole sectors, `info`
  outside memory; Disks, above), and a disk's errors after its first are
  not logged.
- FLUSH has no fallback on macOS: where `F_FULLFSYNC` fails (some network
  or FAT volumes) it is -EIO; libuv falls back to `F_BARRIERFSYNC`, then
  `fsync`.
- An unreadable `FILE.kwsnap` refuses the disk; `js/cli.ts` ignores it.
- `--data F:ro` with an existing F attaches F read-only; `js/cli.ts`
  creates a writable `F:ro`. A missing `G:ro` is created as `G:ro` in
  both.
- With a kernel that does not report its syncs, `{sync}` counts a flush
  only after bit 4 was raised; `js/cli.ts` counts any flush that starts
  after the request.
- The error texts are this host's where `js/cli.ts` throws a JavaScript
  error; a template path is shown as given.
- `--net-mtu` outside 1 to 65535, and a `--net-wisp` URL that is not
  `ws://`, `wss://`, `http://` or `https://` or has no host or a port over
  65535, are refused (255), also next to `--no-net`; `js/cli.ts` takes any
  value.
- `--stats` with a network adds the `[host] net:` line; `js/cli.ts`
  prints none.
- The receive queue holds 16 MiB: past it UDP, ICMP, ARP, DHCP, DNS, RST,
  SYN-ACK and ACK frames are dropped (a dropped ACK is sent when room
  comes) and TCP waits. The send queue holds 512 frames, and a guest frame
  past it is dropped. So a guest that stops taking frames, or sends faster
  than the network thread works, cannot grow these two queues (the rest of
  the memory: Memory, in Network); `js/cli.ts` takes the guest's frames at
  once and queues frames for it without a bound.
- At most 256 DNS lookups are in flight, since each holds a resolver
  call; a query past them gets SERVFAIL. A name with a NUL byte is
  NXDOMAIN with either backend; `js/cli.ts`'s direct backend looks up the
  part before the NUL (`localhost\0x` is 127.0.0.1, `\0localhost`
  SERVFAIL), and with `--net-wisp` it gives the name a fake address and
  sends the NUL to the server. A name over 255 bytes (RFC 1035's limit)
  gets no answer; `js/cli.ts` passes it to the resolver. The guest's bytes
  in `[net] dns` lines are escaped.
- A DNS answer holds the A records that fit one datagram (about 4,000);
  `js/cli.ts` puts every address in it.
- Guest TCP data past the free receive buffer (256 KiB less what the host
  has not sent yet) is not taken, so a guest that ignores the window
  cannot grow the host's buffers; `js/cli.ts` takes every in-order byte.
- TCP answers a window probe or keepalive with an ACK (RFC 9293), so an
  idle connection with keepalive on stays up. It also takes ACKs up to
  the highest sequence sent, sends queued data before a duplicate ACK and
  keeps the guest's MSS within 48 to 65495: each closes a stall, a reset
  or an oversized packet that `js/cli.ts` can have.
- A UDP flow ends 60 s after its last datagram; `js/cli.ts` ends it after
  60 to 75 s (its sweep runs every 15 s).
- A direct UDP flow keeps at most 64 datagrams and 256 KiB while its
  socket cannot send (64 datagrams alone could be 4 MiB), and drops a
  datagram the host's interface has no room for (ENOBUFS); `js/cli.ts`
  keeps 64 until the socket connects, then hands each datagram to Node's
  `dgram` send, which libuv queues while the socket cannot send with no
  limit (its UDP handle only counts the queue).
- An IP header length or TCP data offset under 20 bytes, and TCP options
  past the header, are dropped without a line; `js/cli.ts` reads them as
  they are and logs `[net] dropped malformed frame` when that throws.
- The error texts of `[net]` lines are the OS's (`Connection refused (os
  error 61)`, `getaddrinfo`'s), where `js/cli.ts` prints Node's (`connect
  ECONNREFUSED 127.0.0.1:8080`); UDP to port 0 fails with EADDRNOTAVAIL.
- With `--net-wisp`:
  - data to the server waits while 1 MiB is unsent, and a new stream past
    64 KiB more ends at once, so that a slow link cannot fill the host's
    memory; `js/cli.ts` hands data to the WebSocket while the stream's
    credit lasts and sends every CONNECT;
  - the WebSocket is not read while 4 MiB waits for the guest, the same
    bound against a fast server (Limits, in Network); `js/cli.ts` takes
    all the server sends;
  - a message over 4 MiB ends the WebSocket, so one message cannot take
    more;
  - the first CONTINUE must be on stream 0, as the protocol says;
  - UDP datagrams wait for the WebSocket up to 64 and 256 KiB
    (`js/cli.ts`: 64);
  - a dotted name that is not a plain IPv4 address (a part with a leading
    zero or over 255) goes to the server as a name; `js/cli.ts` reads it
    as an address;
  - when the host ends the WebSocket (the machine stops), it shuts the
    socket without a WebSocket close frame; `js/cli.ts` sends one.
- `--forward` with a bad value, and `--forward` next to `--no-vsock`, exit
  255 with the line of `js/cli.ts`, which exits 1: 255 is this host's code
  for every refused command line.
- A forward port that is taken ends the start as every start error does,
  `[host] kernel exited: cannot forward 127.0.0.1:H to guest port G: why
  (code 1)`; `js/cli.ts` prints `[host] --forward H:G: why`. The forwards
  are bound by the start that `Machine::start` shares, whose errors are an
  exit.
- `--stats` with the vsock device adds the `[host] vsock:` line;
  `js/cli.ts` prints none. Its count of refused sends shows when the guest
  met the overload path.
- `clock_time_get` raises an owed bit 6 (Guest channel), so that a packet
  for a busy guest does not wait for the next yield; Node's worker mode
  looks for its events in the same import. `UNKERNEL_VSOCK_CLOCK_HOOK=0`
  turns it off.
- The guest channel has bounds where Node has none (both presets in Guest
  channel), so that neither the guest nor a host client can make the host
  hold more than the caps say; the CLI's values are ones no ordinary use
  reaches:
  - 1,024 vsock connections per host port and 1,024 in all (64 and 256 in
    the library): a guest REQUEST past a cap gets an RST, a host connect
    ENOBUFS;
  - 16 MiB in each queue between the CPU thread and the channel thread
    (4 MiB in the library): past the from-guest cap the guest's send gets
    -EAGAIN and the kernel keeps its packet, so nothing is lost; Node
    handles each packet inside the import and queues packets for the
    guest without a bound;
  - 256 KiB per stream direction: a writer waits while its pipe is full;
    Node's send list and output streams have no bound;
  - 256 connections per forward (64 in the library): one past it is
    reset, with one log line per forward.
- kwtty sessions (`exec`, `spawn`, `spawn_pty`, `attach`; Node's
  `vm.exec()`, `vm.spawn()`, `vm.attach()`):
  - output nobody reads stalls its session after one pipe (Guest channel
    has the bound), so that the host holds no more than its pipes. Node
    stalls too while no stream is read, and on a pty; but while one of a
    spawn's two streams is read, Node keeps the other's output without a
    bound. Read both streams, or discard one, as Node advises;
  - a session's end is set at EXIT: `wait()` returns then, and the output
    still in the pipes stays readable; Node's `ended` settles once the
    reader has read up to EXIT. So `wait()` needs no reader while the
    output fits the pipes;
  - `exec` has a run timeout (`Command::run_timeout`, ETIMEDOUT) and a
    cancel token (`CancelToken`, ABORTED), each of which ends the program
    with SIGKILL: Node's `timeout` covers only the open, and Node cancels
    through an `AbortSignal`, which a blocking call cannot take;
  - an exec whose kill cannot reach the guest (kwtty does not read its
    socket while the program's stdin is full) is hung up 2 s after the
    kill, its connection is reset, and the call returns its code; Node's
    exec waits for ever there. The hangup is SIGHUP to the program's
    process group, so a program that ignores SIGHUP and never reads its
    stdin survives it. `Process::wait_with_output` does the same past its
    cap, which it checks on the caller's thread as it reads (exec's check
    runs on the channel thread); the result is the same;
  - on a failure (the output cap, a cancel, the run timeout) `exec` drops
    the input not sent yet, so that the KILL goes next; Node keeps writing
    it;
  - `kill` takes a signal name and has no default (Node: SIGTERM on pipes,
    SIGHUP on a pty), since Rust has no default arguments; an unknown name
    is `RangeError` with Node's text;
  - a RESIZE or SIGNAL due when the input ends goes before its EOF frame,
    since it is due at the last byte written before it; past 64 waiting
    RESIZE and SIGNAL frames another is dropped, and a RESIZE replaces a
    waiting RESIZE that is last in the line, so the line has a bound;
  - a write that fails (the connection failed) fails the input's writer:
    that write and every later one give `BrokenPipe`, as a broken pipe
    stays broken in std; Node rejects the one write. A write after the
    end is a `BrokenPipe` `io::Error` too, where Node's is an EPIPE
    `PtyError`;
  - a kernel exit ends a session the same way whichever of the vsock end
    and the session sees it first, on a read, a write or a connect, and
    the session lets its connection go at once. During the handshake that
    is ECONNABORTED, which names the cause; Node's is ECONNRESET. An exec
    whose OPEN went out is ECONNRESET, as Node's, since its program may run;
  - `Command` holds the options of every call, and a field the call would
    ignore is `RangeError` (`spawn_pty`: stdin bytes, the run timeout, the
    output cap, the discard flags; `spawn`: stdin bytes, the run timeout;
    `exec`: the discard flags), as the CLI refuses a flag it would ignore.
    The open timeout and the cancel of `spawn_pty` come from `Command`
    (Node: the options' `timeout` and `signal`);
  - an open timeout over 2^31 - 1 ms runs its whole length, and one past
    `Instant`'s range never ends, since a long timeout asks for a long
    wait; Node's `setTimeout` cuts a delay over 2^31 - 1 ms (`Infinity`
    too) to 1 ms, so such an open times out at once;
  - `attach` takes an id and an optional size (80 by 24 by default);
    Node's also takes a session of a snapshot, with its saved size. The
    saved sessions are listed by `Snapshot::ttys()`;
  - `PtyOptions::detach_timeout` is a `Duration`, rounded up to whole ms
    (past 2^32 - 1 ms `RangeError`), since DETACH carries whole ms and a
    short timeout rounded down to 0 would be the guest's 60 s; Node
    refuses ms that are not whole;
  - a detachable pty with no random bytes for its id fails with ENOBUFS,
    so that every failure of a call has a code; Node throws a plain
    `Error`;
  - `Process` and `Pty` have no `version` or `features`, since the host
    speaks version 1 only and acts on the features itself
    (`Pty::session_id` is `None` when the guest cannot detach), and no
    `exitCode` (`wait()` gives the end); `Pty::resize` never fails, since
    a `u16` size is always in range; and `close()` returns at once, as no
    handle waits for the channel thread (Node's waits for the connection
    to close).
- `Machine::connect` and `GuestStream` (Node's `vm.connect()`), which have
  the shape of `TcpStream`:
  - the port is a `u16`, so only 0 is `RangeError`; Node's RangeErrors for
    65536, 1.5, NaN and -1 cannot arise;
  - a close (`shutdown(Both)`, or the last clone's drop) still sends what
    was written, for 8 s at most, then hangs up, so that a close ends;
    Node's `close()` waits without a limit;
  - the session reads ahead up to the reader's pipe (256 KiB), which
    bounds it; Node's pull stream holds nothing ahead. So up to one pipe
    of bytes taken before `shutdown(Read)` or a close stays readable, then
    end of file;
  - a write returns once its bytes are in the stream's pipe, as
    `TcpStream`'s does with the socket buffer; Node's write resolves once
    they are sent;
  - errors are `io::ErrorKind`s: `ConnectionReset` both ways on a reset,
    `ConnectionAborted` both ways at the machine's end (Node: a VsockError
    ECONNABORTED on the readable), `BrokenPipe` for a write after
    `shutdown(Write)`, a close or the guest's shutdown of its reading
    side, `TimedOut` for the read and write timeouts (Node has none), and
    `InvalidInput` for a zero timeout, as std;
  - no `closed` promise and no reset (Node's `writable.abort()`), as
    `TcpStream` has neither;
  - `try_clone` shares the timeouts, as a socket's clones do; reads from
    two clones run side by side, and bytes go to whichever read takes
    them, as with `TcpStream` clones; `shutdown(Write)` never blocks and
    wakes a write that waits with `BrokenPipe`, as Linux wakes a blocked
    send; `shutdown(Read)` after `shutdown(Both)` does nothing.
- Forwards (`--forward`, `Machine::forward`):
  - a client that ends its sending side before the guest answers, having
    sent nothing, is reset; Node opens the session and passes the
    half-close. At the TCP level a close and a half-close look the same
    until a write, and a client that leaves before the guest answers must
    leave nothing behind; so a client that half-closes at once and waits
    for the guest's reply gets a reset;
  - the client's bytes are read into its pipe (256 KiB) before the guest
    answers, and the pipe bounds them, since a read is how the loop sees
    a client that leaves before then; Node keeps the socket paused until
    the guest answers (`pauseOnConnect`);
  - a guest reset after data gives the client the bytes already in its
    pipe, then the RST, since the bytes before an error stay readable in
    every pipe;
  - the listen backlog is 128, std's and `mio`'s; Node's is 511;
  - an accept error of the listener (EMFILE) is logged once per forward
    (`[host] forward to guest port G: accept: why`) and the listener tries
    again every 100 ms, since no new event may come for the clients in
    its backlog; `js/cli.ts` logs `[host] forward H: why`;
  - `Machine::forward` logs no `forwarding` line, since a forward made
    while the machine runs is the embedder's to report (the forwards of
    the options log it, as `--forward`); `Forward::close` returns once its
    request is queued and the listener closes at the channel thread's next
    turn, since no handle waits for that thread; a dropped `Forward` goes
    on until the machine ends.
- The vsock end (Node's `js/core/vsock.ts`):
  - a packet shorter than 44 bytes is dropped and counted as a violation,
    as every other guest packet that does not parse, so that the count
    holds every bad packet; Node drops it without a count. The count stays
    inside the crate;
  - a guest SHUTDOWN before RESPONSE is ignored, so that the connect still
    ends with RESPONSE, an RST or its timeout; Node ends the connection and
    leaves the connect without an answer;
  - "both directions done" is checked at the guest's SHUTDOWN too, so a
    connection whose reader stopped ends in order once the guest shuts its
    receiving side; Node waits there until the host's writer closes;
  - the host end keeps no send list of its own: a stream's bytes wait in
    its pipe, the one bounded buffer, and the host's SHUTDOWN(SEND) goes
    once they are out;
  - a restored machine's host connects from a random port at or above
    49,152, set before its forwards and boot commands can connect, since
    the snapshot's kernel may still answer the first ports late; Node
    always starts at 49,152 (`#nextPort`).
- The library against Node's SDK (`js/node.ts`):
  - `Options::default()` has the device with the closed limits and nothing
    listening; Node's SDK has it on, without limits. `exec` needs the
    device, a device with no listener gives the guest nothing (its
    connects are reset), and a server with many machines needs the bounds;
  - calls block and every handle is `Send`, with no async runtime; errors
    are `SessionError` with Node's codes (`SessionCode::name()` gives
    Node's name, `RangeError` for a RangeError), and streams give
    `io::Error`;
  - dropping the last `Machine` clone stops the machine without waiting
    (code 1, `the last machine handle was dropped`), since a machine
    nobody holds could not be stopped;
  - the error texts are this host's where Node's name a JavaScript call or
    option: `exec needs a program (file)`, `went over the output cap`,
    `exec was cancelled`, `needs the vsock device, which this machine has
    not (Options.vsock is None)` (Node: `exec() needs a program (file)`,
    `went over maxBuffer`, `exec() was aborted`, `... it was created with
    vsock: false`). The codes are Node's.
- Mounts (`--mount`, `Machine::mount`) against `js/cli.ts` and Node's
  SDK:
  - a mount's backend calls run on up to four worker threads of its own;
    Node calls a backend from its one JavaScript thread (its host folder
    does the I/O on libuv's pool), so a backend that blocks there, such as
    a slow computed file, holds up every mount. Here a slow call must not
    hold the others up, and a hung call must not hold the channel thread.
    The server bounds the work: 32 jobs per connection, and no reading
    while 32 replies wait for credit; Node has neither bound;
  - `HostDir` answers ESTALE where Node's host call would follow a
    directory swapped for a symlink into a path (by a host program, or by
    the guest through a second mount). Following it reads and writes
    outside the shared folder;
  - a hard link needs no swap lock: it is checked on handles and
    undone when the new name is not the file that was checked. Node's
    lock, its 10 s waits and its EAGAIN answers do not exist here;
  - a FIFO or socket opened for writing, and a size change on one,
    answer EPERM (Node: ENXIO), because an open of a FIFO could block the
    worker;
  - create, mkdir, symlink, remove, rename and link of `/` answer EBUSY
    (as `MemFs`); Node passes them to the host, where a remove could
    delete the shared folder itself;
  - a time the guest does not set is left alone (`UTIME_OMIT`) and times
    keep nanoseconds; Node sets the other time again from a stat as
    float seconds, which loses the sub-millisecond part;
  - error texts hold the guest path, never a host path;
  - empty parts of a path (`//a`, `a/`) are dropped; Node passes them to
    the host, where a trailing `/` requires a directory;
  - the walk has no PATH_MAX limit, and on Linux a path that `openat2`
    finds too long is walked; Node answers ENAMETOOLONG for a host path
    over it;
  - the guest's modes (create, mkdir, setattr of a path or an open file)
    lose setuid and setgid (`0o6000`) and the sticky bit stays, with no
    opt-in, the CLI too; Node passes the mode to the host, so a guest
    `chmod 4755` there makes a set-id program owned by the host account;
  - a mode change on a symlink is ignored, as in Node. On Linux it goes
    by path with `fchmodat` and no-follow, which an old glibc (before
    2.32) or a system without /proc answers with EOPNOTSUPP; Node has no
    such limit;
  - there are no Windows mode bits (this host has no Windows);
  - a directory with search but no read permission is walked, as on
    Node (the handles are `O_PATH` or `O_SEARCH`, not `O_RDONLY`);
  - the server answers a message shorter than its fields with EINVAL and
    no log line (Node: EPROTO, or EIO with a log line); a Tversion before
    attach keeps Node's EPROTO. The assembler's maximum follows the
    negotiated msize, where Node's stays at 131,072;
  - a Tattach on a fid in use releases its open file (Node leaks it);
  - Tunlinkat, Tremove and Trename call getattr first, so a backend
    without `remove` answers ENOENT for a missing name (Node: EROFS);
    the trait cannot say that a method is missing;
  - Tgetlock echoes the client id's raw bytes (Node decodes them and
    changes invalid UTF-8); a time before 1970 in Rgetattr is written as 0
    (Node derives a nanosecond part from the negative time); the log text
    of a reported error is its name and message, with no stack;
  - a Tlopen with O_TRUNC whose getattr then fails drops the opened file
    (Node keeps it on the fid);
  - the caps are the limits' (16 mounts, 1,048,576 fids, 1,024 open
    files and 128 MiB of fid paths and cached listings per mount in the
    library; none in the CLI). Node has none. A listing read to its end
    is dropped at once (Node keeps it until the fid's next readdir at
    offset 0, its open or its clunk);
  - a refused `--mount` exits 255 (Node: 1) and a guest path given
    twice is refused: "--mount: the guest path P is given twice". Node
    keeps the first folder at the path and refuses the second with
    `[host] P: already mounted by this SDK`. A missing value after
    `--mount` gets this host's "needs a value" line (Node's text is for
    an empty value);
  - a folder that cannot be opened is refused at start (exit 1 before the
    kernel is read, `[host] --mount: cannot open DIR: ERR`); Node finds
    it at the guest's first request;
  - `MemFs`'s host API is `write_file`, `write_computed`, `write_link`,
    `mkdirp`, `read_file`, `rm`, `mv`, `list`, `stat` and `exists`, with
    no object trees and no `readText`; `list` of a missing path or of a
    file is empty (Node throws); a panicking change listener is caught,
    and a change a listener makes is reported after the current one to
    every listener, in order (Node reports it nested); an unlinked
    inode is freed at its last close (Node waits for the garbage
    collector);
  - `MemFs::with_capacity(bytes)` bounds the file data, names, link
    targets and 64 bytes per inode, the host's writes included: a size,
    a write or a new name past it answers ENOSPC and allocates nothing,
    and statfs shows the capacity. `MemFs::new()` has no bound,
    as Node's `MemoryFs`: give a guest you do not trust a capacity;
  - `FsFile::caps` exists (above);
  - a `Mount` that is dropped stays mounted, as a Node handle that is
    garbage collected does; `unmount` is the only way out;
  - `unmount` of a boot mount that is still mounting returns Ok at once
    and cancels its run, as Node's `gone()` does;
  - a mount program that ends without an exit status (the session was
    closed or lost) gets its own message, `kw9p ended without an exit
    status`; Node prints "exited with null". `Machine::mount` checks the
    path before the device and the machine's end; Node checks those
    first;
  - the mount's deadline completes the mount at once and sends a kill; it
    does not wait for the program's exit, so a guest that never reads
    the kill cannot hold the caller past the timeout.

- Host commands, WASI programs, kwshm, the raw vsock API and `fetch`
  (the library's calls and what `--wasi` and `--shm` show of them):
  - caps that Node's code does not have: command runs at once
    (`commands_running`), the bytes of a run's arguments and environment
    (`command_args`; each frame before START counts its payload plus one
    byte, so empty and skipped frames count), program threads at once
    (`program_threads`), and the
    shm request queue (`Shm.requests`). Each bounds a queue or thread count
    that a guest could otherwise grow; the closed preset's values are
    small, the CLI's are not reached by ordinary use;
  - `--wasi` with `--no-vsock` exits 255 (`--wasi needs vsock (kwwasi
    connects over it); drop --no-vsock`); Node exits 1. A refused flag
    exits 255 throughout;
  - the CLI keeps no `WasiServer` handle, so it prints no WASI statistics at
    the end; `--shm` opens nothing itself;
  - shm has no `views()` and no `readSync()`: the pages are kernel memory
    that only the CPU thread may touch, so `read` and `write` are copy jobs
    that thread runs; Node's inline mode reads them in place;
  - one shm timeout per machine (`Shm.timeout`), where Node takes one per
    call; a Rust call has no options object for it;
  - a late answer to an OPEN or CREATE that timed out gets a CLOSE queued;
    Node (`js/core/shm.ts`) drops an answer whose tag is gone. A dropped
    `ShmFile` of a host export closes it, as Rust's ownership asks;
  - after the machine's end shm calls fail with the bare text `the kernel
    exited`; Node's has `WHAT: ` before it. Error codes are named from the
    whole Linux table (EINTR is `EINTR`); Node's table has 19 names and
    says `E4` for the rest. A page list needs no 4-byte alignment (Node
    throws a RangeError);
  - no `listen(port, onConnection)`: a callback would run embedder code on
    the channel thread. `accept` and `accept_timeout` replace it, and a
    service in this crate uses a sink. `vsock_stats` after the machine's
    end gives the last counts; the stream errors say `vsock: the kernel
    exited` where Node's have no `vsock: `;
  - a `vsock_connect` timeout past `Instant`'s range never fires; Node's
    `setTimeout` cuts one over 2^31 - 1 ms to 1 ms. A `VsockStream`'s close
    sends what was written for 8 s at most, then hangs up; Node's waits
    for the guest's credit without a limit;
  - a command's `stdin` read after the guest process is gone fails with
    `BrokenPipe`, also when bytes were left; Node's stream ends. A handler
    runs on a thread of its own, since it is blocking code; a silent live
    guest holds that thread until its connection or the machine ends;
  - `Ending::Refused` (a failed instantiation, no `_start`) is EXIT 126 with
    Node's text. A module that defines its own shared memory is refused
    with 126 in both presets, since the reaper could not see that memory to
    sweep it. A 64-bit memory is found by a scan of the module's sections at
    compile, with Node's text;
  - a WASI pointer outside memory is EFAULT, and its output pointers are
    checked before the request goes out; Node's `DataView` throws. A request
    or reply shorter than its layout is EIO;
  - poll sleeps are exact nanoseconds, where Node rounds up to
    milliseconds, and `clock_res_get` answers 1 ns;
  - `READLINKAT`'s reply limit is a fixed 4,096 + 64 bytes, since Node's
    request carries no length;
  - modules are compiled by Cranelift at their first run in the machine, on
    the program's own thread, with no pool of idle threads and no disk cache
    (Node's `WasiExecOptions` has `idleWorkers`); a program's memory has no
    cap beyond wasm32's 4 GiB; a program thread is a host thread, not a
    worker;
  - wasi-threads, as above: one parked thread of a killed program may outlive
    the 5 s reaper and is counted and logged;
  - an iovec list or a `poll_oneoff` subscription list past 1,024 entries is
    EINVAL, which bounds the host memory one call takes; Node has no cap;
  - `WasiStats` counts on its own terms: `started` counts every START (a
    refused one too), `failed` counts EXIT 126 refusals as well as traps,
    and `running` counts connections whose first frame is still unread;
    Node counts started and failed programs only in `Program.run`;
  - `fetch`: a head over 65,536 bytes fails (Node's check lets 65,537 pass),
    trailers are bounded to 64 KiB in all (Node reads trailer lines without a
    total), a `Content-Length: 0` response finishes at its head, the URL
    parser is hand-written (no dot-segment normalizing; credentials and
    non-ASCII hosts are refused), and header names go out as the caller
    wrote them. A `Reader` body is read on a thread `fetch-body` that stays
    until the reader returns, since a caller's `Read` cannot be
    interrupted;
  - error texts are this host's where Node's are a JavaScript error's.
    `fetch` reads response header bytes as Latin-1 text and refuses a
    request header that is not Latin-1 or holds CR or LF.
- Many CPUs (`--cpus N`; Many CPUs, above):
  - there is no console ring: one locked output keeps the order of the
    writes of all CPUs;
  - `--cpus N` does not imply `--worker`: there is no worker mode and
    CPU 0 is the machine's thread;
  - the JIT budget is per machine, not per CPU;
  - the warning for more CPUs than the host has threads names Rust's
    function: `(std::thread::available_parallelism())`;
  - CPU 0's idle ends on an IPI through the `irq0` thread, not through
    `Atomics.waitAsync`;
  - the other CPUs end at stop points, their clock read among them, not by
    `worker.terminate()`; after a guest panic a kernel without the D7 fix
    leaves them parked until the process ends (Many CPUs, above; the end
    waits 2 s for them either way), and a Rust panic on a CPU's thread ends
    the machine with `host panic`;
  - `--cpus 0` and `--cpus 33` exit 255 (js/cli.ts: 1), and `--cpus` takes
    decimal digits only (`Number()` also takes `0x10` and `1e1`); `--smp` is
    refused (js/cli.ts ignores a flag it does not know, so upstream's CI
    `--smp 2` steps run on one CPU there);
  - the library derives the SMP kernel from a bundle itself when `cpus` is
    above 1 (Node's library needs `loadKernelModule(src, { smp: true })`;
    its CLI derives); `stats().cpuLimit` is not ported: `Machine::cpus()`
    gives the count and the log line the reason;
  - `sched_yield` on another CPU is a stop point (Node yields to the
    worker's event loop for V8);
  - the kernel calls `wasm_stack_drop` from idle too, and here the ids wait
    for that CPU's next task switch (R2), so an idle CPU frees moved stacks
    later than in Node;
  - the patch decoder has Node's texts and walk (the extra bytes checked
    first); this host's stricter checks come before any allocation and
    give texts Node lacks where Node would loop or give wrong bytes: a
    LEB128 past 64 bits is `kernel patch: truncated`, the controls' sum is
    checked against the target length and a target over 4 GiB is `corrupt
    control`, and `kremap: truncated module`, `kremap: bad LEB128` and
    `kernel bundle: bad section` exist; both hashes are always checked (Node
    skips them without `crypto.subtle`);
  - a CPU started twice logs `[host] cannot start CPU N: it was started
    before` (own text); a failed `irq0` spawn reuses `[host] cannot start CPU
    N: ERR` and `wasm_cpu_start` answers -38; `[host] the interrupt watcher
    did not stop; left running` is also own;
  - an SMP kernel without a shared memory runs on one CPU with `[host]
    this kernel's memory is not shared: N CPUs asked, it runs on one`;
  - an instantiation failure reads `cannot instantiate the kernel: ...`
    (Node: `instantiation failed: ...`), and the kernel's kind is read
    before the engine, so a damaged import section fails before the
    compile;
  - a patch error ends the boot with exit 1 and Node's text `Deriving the
    SMP kernel from the bundle failed: kernel patch: ...`, without this
    host's `cannot load the kernel` prefix, as Node;
  - `[host] jit:` sums the fields this host's `JitStats` has (it has no
    collected or retained fields; `max_live` is summed as Node's key list
    does, `max_compile` is the largest).
- Snapshots and the JIT reset (Snapshots, above). The file, its JSON shapes
  and its disk identities are Node's, both ways. The CLI-visible ones are
  also in `--help`.
  - **A stop or a commit on SMP.** Node terminates the held CPUs' workers
    at the point. Here CPU 0 answers 0 and every CPU runs on to its next
    stop point in discard mode (wasmtime cannot end a thread in a wasm
    wait); the guest cannot see it.
  - **Decoding is bounds-checked.** A cut-short or corrupt file gives a
    `snapshot: ...` text where Node may give a RangeError or zeros (a file
    cut in half is `snapshot: the file is cut short`; Node's `DataView`
    throws its own range text). A
    header without a valid `memoryBytes`, `inputBytes` or `chunks` is `the
    header has no valid NAME`; a missing version is `unsupported snapshot
    version undefined`, as Node's.
  - **A 64-bit memory snapshot is refused**: this host runs 32-bit kernels.
  - **Seals are synchronous inside the import**, so the kernel waits at its
    point for the `fdatasync` where Node's seal runs on; a snapshot is
    delivered only after its disks are durable, as Node's is. `sync()` during
    a hold always answers Ok.
  - **The JIT reset** has no Node counterpart (V8 collects JIT code). It is
    on by default; `--no-jit-reset` and `Options.jit_reset = false` keep
    the budget's interpreter fallback. Each reset prints the guest line
    `random: crng reseeded due to virtual machine fork`, since `kw_resume`
    reseeds the RNG as a VM fork; hiding it needs a kernel flag. A kernel
    without `kw_resume` never resets.
  - **Devices this host lacks.** display, sound, soundIn, camera and gpu are
    refused with Node's text. Saved serial, bluetooth, usb and input state is
    kept in the file and not restored, since this host has no such device
    (item 7).
  - **A failed restore check** prints `[host] kernel exited: snapshot: ...
    (code 1)`; Node prints `[host] boot failed: BootError: snapshot: ...`
    with a stack. A snapshot file that cannot be read prints `[host] cannot
    load the snapshot REL: MSG` with Rust's io text (`No such file or
    directory (os error 2)`), not Node's `ENOENT: ...`.
  - **Commit and hold are Rust closures** on the `snapshot-commit` thread. A
    panic is a rejection (a commit; its message is the reason, `a panic
    without text` if it has none) or a stop (a hold). A stop during a commit cancels the
    token at once and answers `snapshot: not committed (the commit did not
    finish before the stop); the kernel has ended (REASON)`; Node waits for
    the commit until its timeout. The timeout's text is in whole ms. Another
    text of ours: `cannot start the commit thread: E`.
  - **Nested JSON keys are sorted** (serde_json); the top-level order is
    Node's. Both decoders read by key.
  - **No worker mode.** Node refuses a save with host mounts when it runs
    SMP in a worker; this host saves them at any CPU count.
  - **The CLI waits** for queued `{save=}` writes in `main`, after `run`
    returns, also after a `--timeout` (the stop goes through the machine;
    Node waits only on the kernel's exit). A `{suspend=}` is no difference:
    it commits as Node's (js/cli.ts, f6a33f4). The grace exit (a kernel that
    reaches no stop point in 2 s) does not wait, but it never fires once
    `run` has returned. The size uses `{:.1}`, which differs from
    `toFixed(1)` only at an exact `.x5` tie. Error texts for a failed stat of a disk file
    (`cannot stat its file: E`) and a failed sidecar write (`cannot write
    its P.kwsnap: E`) are ours.
  - **`Options.cpus` 0 means not given** (item 5 read it as 1): the CLI's
    `--cpus` gives the snapshot's count at a restore, and another count is
    refused (`the snapshot has N CPUs, this machine has M`).
  - **The MAC is always compared**, since `Net.mac` is not optional (Node
    compares only when one is given). The CLI's default is Node's
    (52:54:00:12:34:56), so default files cross; a file saved with another
    MAC needs that MAC here. A restore needs the devices as saved:
    `--shm`, `--no-vsock` and `--no-net`.
  - **Clocks.** The machine clock starts before the kernel is read, so
    the guest's uptime trails it by about 1.1 s at a boot (Node: about
    0.14 s) and `monotonicMs` in our files runs ahead of the guest's uptime
    by that. Restores on either host only use differences, so files cross.
  - **A returning `kw_resume`** (CPU 0) and a secondary's entry give Node's
    texts and exits (Many CPUs, above).
  - **The guest channel.** The mount's reopen runs as one job on its
    workers and the connection reads nothing until it is back, so
    `RestoreState` answers at once; one request timeout covers the whole
    job (Node times each file), and on a timeout every file in it answers
    ESTALE. The save first takes the guest packets still queued (Node
    has no such queue) and counts an owed RESPONSE, CREDIT_UPDATE or
    CREDIT_REQUEST as `vsock packets` (Node's already sits in the queue); a
    reply waiting for credit is `its connection: data on the way`. Saved
    mount paths are normalized, as Node's. A snapshot that the channel
    thread does not answer within 2 s is `snapshot: the guest channel did
    not answer` (also at a restore, exit 1). The mounts that were given but
    not saved start before `kw_resume`, not after boot; either way they wait
    for kwtty. A shm page list the host refused (outside memory, not
    4-aligned: Node traps on it) is saved as empty runs, so a read after
    the restore is EIO.
  - **A reset's keep set** holds every connection the host has not closed,
    connecting and closing ones too, and the drained guest packets first;
    with no answer within 2 s the reset logs `[host] jit reset: the guest
    channel did not answer; the guest resets its connections` and goes on
    with an empty keep set.
  - **Threads.** `snapshot-commit` and `snapshot-drop` are not joined
    (T5); when the OS cannot start either, the closures are leaked and
    nothing is logged. The drop is asynchronous: a refused request's
    captures drop shortly after the caller has its answer.
- Item 7: the catch-up with upstream's main 8a09fc1 and the server parts
  (the owner's scope A, 2026-12-07). Each difference with its reason:
  - **Refusals by name.** The 23 flags and 8 `--input` tokens that Node runs
    and this host lacks (`--bluetooth`, `--camera`, `--display`, `--gpu`,
    `--profile*`, `--serial`, `--sound*`, `--tailscale*`, `--usb`,
    `--worker`; the tokens `fb`, `key`, `rel`, `btn`, `wheel`, `abs`, `abtn`
    and `awheel`) end with `[host] --NAME: this host does not have it yet`
    (a token: `[host] --input {NAME=...}: this host does not have it yet`)
    and exit 255, before anything starts, also `--camera=h264` as
    `--camera`. Node ignores a flag it does not know and runs these. 255 and
    stderr are this host's refusal path (Node has no unknown-flag path to
    copy); the token's `(it has ...)` tail is gone, since `--help` lists
    what the host has. A test reads `js/cli.ts` in `UNKERNEL_DIR` (an unkernel checkout) and
    fails for a flag or token that is neither parsed nor refused by name.
  - **Bit 10 is on** (`CAP_WIDE_MUL`): wasmtime has wide arithmetic, so
    kwemu's UMULH and SMULH compile; on Node 24 it is off (JIT, above).
  - **Route handlers** are Rust closures on threads of their own, at most 64
    routed connections at once; string routes use `ureq` with the bundled
    Mozilla roots, ask for `identity`, decode gzip and deflate and answer 502
    for another coding; a failed string fetch's 503 body has ureq's error
    text (Node: `fetch failed`); a `Bytes` body always sends Content-Length;
    the status text is Node's reason table (ureq keeps none); routes answer
    GET and HEAD only, as Node; a handler's caught panic also prints Rust's
    panic line. Node has no cap on routed connections. A request head over
    16 KiB is 431 also when its end came in the same write (Node parses
    it).
  - **Routed addresses are name addresses**: the address `Policy` (this
    host's own) does not apply to them, and routed names resolve with
    `Policy.dns` off.
  - **Policy verdicts** run on a pool of 4 threads and are synchronous
    closures (Node: functions that may return a promise); a panic refuses
    with Node's log line (Node: a throw or rejection) and also prints Rust's
    panic line. UDP flows waiting for a verdict are capped at 64 datagrams
    and 256 KiB (Node: a count only). The policy is also asked for each DNS
    lookup (`Transport::Dns`; `Refuse` is NXDOMAIN), so an allowlist can
    close DNS tunnelling (Node: lookups pass unasked). A lookup of a name
    that does not normalize makes its addresses forget their old name (Node
    keeps it, so a reused Wisp placeholder kept an allowed name). Over Wisp
    an allowed TCP connection to a placeholder CONNECTs the name in
    `dns_name`, lower case and without a trailing dot (Node: the
    placeholder's name when the stream opens, as the guest spelled it). A
    routed name's other port gives the policy the host 0.0.0.0 and the name in
    `dns_name` (Node: the name as the host). With `NoHost` a name policy is
    ignored without a log line. There is no `close()` or ping on the policy.
  - **A UDP verdict that names a host** refuses the flow with one log line
    (Node's Direct backend resolves it); no case needs it yet. Direct
    checks the address `Policy` on a connect by name (the first allowed
    address; 127/8 and 0/8 only with `host_loopback`; else `NAME: A denied
    by the network policy`), also when the name is an IPv4 literal (a
    sniffed SNI or Host, a verdict's host, or a route named by one, through
    a name policy too: Node connects to it unchecked), and on a UDP
    verdict's address (refused as port
    unreachable); by-name lookups share Direct's 4 DNS threads.
  - **The guest WebSocket** is a blocking Rust API (`recv`, `send`,
    `close`, `closed`); `send` returns whether the frame went out (Node's
    promise resolves either way). URLs with credentials are refused (Node
    drops them); the abort text is `websocketOver: the request was
    aborted` (own); a failed request write gives `Io(kind)`; `close()` may
    wait up to `close_timeout` for a send in progress.
  - **The kernel patch decoder** now matches Node's rules and texts; the
    stricter pre-checks above stay (Many CPUs).
  - **A restore turns the kernel's sampling off** as Node's `profileOff`
    (the flags word of `kw_prof`, version 2, is set to 0); a kernel without
    `kw_prof` is untouched, and a JIT reset does not (the image is this
    process's, whose flags this host never sets).
  - **Upstream's a4246fb** (prestarted CPU workers) is not ported (Many
    CPUs).

## Not there yet

Item 7's scope (the owner's, 2026-12-07) is the server parts and the
catch-up with upstream's main d972500. The desktop and newer parts are
refused by name until a real use needs them, and then each comes with its
own snapshot state (a saved state of a device this host lacks is kept in the
file and not restored, so snapshots from Node still restore here).

- Rows of the d972500 catch-up that were left out (upstream's commits):
  - 9ee2bda: the 9p mount option `inodes: "path"` does not exist here. A Node
    snapshot made with it restores here with other inode numbers, so the
    guest gets ESTALE, instead of being refused.
  - 00fc8eb: `snapshot({ forkDisks })` files (version 2) are refused.
  - 5e4e6ce: the host never sets `KWBLK_F_ANY_CPU`, so reads of a disk go
    to CPU 0.
  - 29f3bb1: the knock to host port 1022 is refused like any other connect.
  - 9ef069f: kwtty's longer OPENED (the replay count) is read and ignored.
  - 8d0d14a: string routes answer pipelined requests one at a time.
  - 294f213: a disk request is one pread or pwrite per segment, not
    preadv/pwritev.
- The desktop and device parts: display, input (the tokens `fb`, `key`,
  `rel`, `btn`, `wheel`, `abs`, `abtn`, `awheel`), virtio-gpu and GL,
  Vulkan and VA-API, sound out and capture (`--sound*`, `--sound-in*`),
  camera, serial, Bluetooth and USB. Each device import answers "not
  present", and its flags and tokens are refused by name (Differences, above).
- The profiler (`--profile*`; a restore only turns the kernel's sampling off)
  and kwemu's stats lines for it.
- ConsoleRouter.
- Worker mode (`--worker`): not planned, by design (a CPU here is a native
  thread).
- Tailscale (`--tailscale*`) on the network.
- The 64-bit-memory kernel (`vmlinux`).
- Windows.
- JIT speed: no compile cache for JIT modules, no background compiles.
- Measured snapshot and reset speed (the numbers wait for the end of the
  program).
- A public wasmtime API for several suspended calls on one Store, which
  would remove the `unsafe` gap of `tasks.rs`.
- A second known gap: the host reads and writes guest bytes that another CPU
  may write at the same time. The kernel protocol gives an import the bytes
  it works on, so a race is a kernel bug, but nothing here checks it.
- An idle CPU that has more than 4,096 parked tasks moved away and dropped
  before its next task switch keeps the stacks past the 4,096th until their
  tasks start afresh on it or its Store ends: the list of ids to drop is
  bounded.
- Routes answer GET and HEAD only (Node's contract). A host call with a
  payload needs a POST with a body: an extension of that contract, to be
  designed with its first user and offered upstream.

## Checks

For a change (`UNKERNEL_DIR` set to an unkernel checkout), from the workspace root:

```sh
cargo +stable fmt --all --check
cargo +stable clippy --workspace --exclude wasmkernel-guest --all-targets -- -D warnings
cargo +stable clippy --workspace --exclude wasmkernel-guest --all-targets --all-features -- -D warnings
cargo +stable build -p wasmkernel-guest --target wasm32-wasip2
cargo +stable build -p wasmkernel-guest --target wasm32-wasip2 --features wasmcloud-names
cargo +stable test --release -p wasmkernel-sandbox -p wasmkernel-wit --all-features -- --show-output --test-threads=2
cargo +stable test --workspace --exclude wasmkernel-guest --all-features -- --show-output --test-threads=4 --skip a_ring_round_trip_costs_about_half_an_exit
# alone, 3 times, once the 1-minute load average is under 4:
cargo +stable test -p wasmkernel-lane --test engine -- a_ring_round_trip_costs_about_half_an_exit --exact --nocapture
```

For a change to the server's supervisor, workers, builders or confinement, also run on Linux
(`deploy/linux-test.sh` runs a command in a `rust` container, as root): the confinement tests
`sh deploy/linux-test.sh cargo test --release -p wasmkernel-server --test confine -- --ignored
--test-threads=1`. Then build the test binaries with `cargo test --release -p wasmkernel-server
--no-run` and run the binaries of `tests/workers.rs`, `tests/bases.rs` and `tests/confine.rs`
(the last with `--ignored`) through `sh deploy/linux-test.sh --pod`, with
`WASMKERNEL_TEST_CONFINE=1`. The `--pod` mode keeps only the `SETUID` and `SETGID`
capabilities and Docker's default seccomp profile, as a pod does. `KERNELS=<folder of kernel
sets>` mounts the sets and sets `WASMKERNEL_TEST_SET`. Without `WASMKERNEL_TEST_CONFINE=1` the
suites run unconfined (`confine = false`, `allow_unconfined = true`), as CI's non-root run does.
`tests/bases.rs`'s `a_second_accounts_first_create_takes_under_100_ms` prints the median of five
new accounts' first creates and asserts that it is under 100 ms only with
`WASMKERNEL_TEST_TIMED=1`, which a loaded suite run and CI never set. Run it timed, alone, on a
quiet machine (nothing else heavy running; if your machine has a lock for timed runs, take it),
after a release build with the shipping profile: `WASMKERNEL_TEST_TIMED=1 WASMKERNEL_TEST_CONFINE=1 KERNELS=<folder of kernel sets> sh
deploy/linux-test.sh --pod <the bases test binary> a_second_accounts_first_create_takes_under_100_ms
--exact`, and again without `WASMKERNEL_TEST_CONFINE=1` and `--pod`.

The second-to-last test line runs the `wall_` vector tests of `wasmkernel-lane`
(see "Wall proof"). For a change to `proofs/wall/`, or to code its vectors
cover, also run from `proofs/wall/`: `lake build`, which must print no
warning, and `lake exe wall-vectors --check`, which must exit 0.

GitHub runs the lines above on Linux arm64 (`.github/workflows/ci.yml`), without the
ring latency test, and the Golem tool's checks: for each pull request, and each night
on main if main has a new commit. A push straight to main is therefore checked the next
night; to check it at once, run `gh workflow run ci --ref main`. `scripts/check-tests.sh NAME THREADS CARGO_TEST_ARGS...` runs one
test line with the full check's rules for skips and for failed tests; use it on a Mac
too. The lane's machine tests need an arm64 Mac, so CI does not run them. The kernel
set (set R) and the test files come from the release `test-files-2` of the private
repository `Aditya1404Sal/wasmkernel-test-files` (its images hold GPL programs without
their sources); set Q, which the lane's tests compare set R with, is the kernel folder of
its release `test-files-1`. CI reads them with the read-only token in the secret
`TEST_FILES_TOKEN`; a pull request from a fork gets no secrets, so its kernel tests are
skipped with a notice. The test lines run on arm64 and on x86_64 Linux, and both must
pass. On both, the `crates` part ends with the confinement tests as root: it builds
`tests/confine.rs` and `tests/workers.rs` with `cargo test -p wasmkernel-server --test confine
--test workers --no-run` as the runner's user, so that no file of root's lands in `target/` or
`~/.cargo`, runs the confine binary under `sudo -E` with `--ignored --test-threads=1`, and, with
the test files, the workers binary's `two_accounts_run_in_two_processes` with
`WASMKERNEL_TEST_CONFINE=1`. The job `image` builds `deploy/Dockerfile`
for the runner's architecture and keeps it on the runner. The job `kind` runs only in a run by
hand (`workflow_dispatch`; `gh workflow run` above starts it too): on x86_64 it builds the
amd64 image, makes a kind cluster from `deploy/acceptance/kind.yaml` with kind and kubectl
pinned by checksum, takes kind's mounts over files off the node's `/sys` (which make the
kernel refuse a `hostUsers: false` pod's sysfs; deploy/README.md), starts a container beside
the node, and runs `deploy/acceptance/run.sh` with that container and the kind network's
gateway in `WALL_EXTRA`; its output, what user namespaces may mount on the runner and in the
node, and the cluster's facts are the artifact `kind-acceptance`.

Also build the fixture `crates/wasmkernel-wit/fixtures/agent-p3` for `wasm32-wasip2` in release, and again with `--features wasmcloud-names --target-dir crates/wasmkernel-wit/fixtures/agent-p3/target/wasmcloud`. The examples are not workspace members: build and lint each with `--manifest-path`.

On macOS, `cargo test` runs through `scripts/macos-sign-run.sh`, which signs test binaries and the CLI with the hypervisor entitlement.

The `rust` blocks of `README.md`, `docs/usage.md` and `crates/wasmkernel-sandbox/README.md` are doctests of `wasmkernel-sandbox` (`no_run`), so the test line above compiles them. Change a README's code and the crate's API together.

The full check also reads the output of the tests. A real-kernel test that does not find its kernel set prints `skipped: set WASMKERNEL_TEST_SET` and passes, so the check fails on any `skipped:` line except three platform skips (a file name that is not UTF-8 on macOS, Node's `up-mount` snapshot made on macOS, and a file-mode test when the tests run as root) and the lane's tests on a kernel set without lane support (`has no lane support`: set Q on macOS; set R in `UNKERNEL_TEST_KERNEL` and `UNKERNEL_TEST_SMP_KERNEL` runs them). The tests of `wasmkernel-sandbox` and `wasmkernel-wit` read `WASMKERNEL_TEST_SET` (a set folder), `WASMKERNEL_TEST_CPUS` (default 2) and `WASMKERNEL_TEST_CACHE` (the config's `cache_dir`; unset, a temporary folder). A failed test is run again alone 3 times: if all 3 pass it was load-only, otherwise the check fails.

On every host the lane's tests (`lanetest.rs`) that run there need `WASMKERNEL_TEST_SET_Q` (without it `set_r_with_the_lane_off_equals_set_q` prints a skip line). On an arm64 Mac they need set R in `UNKERNEL_TEST_KERNEL` and `UNKERNEL_TEST_SMP_KERNEL`, and two folders, or they print `skipped: set NAME`: `WASMKERNEL_TEST_LANE_GUESTS` (the lane's test guests, built as below) and `WASMKERNEL_TEST_SET_Q` (set Q's folder, which the run of set R with the lane off is compared against). `WASMKERNEL_TEST_STRESS_SECS` shortens `shootdown_stress_for_five_minutes` and `shootdown_stress_while_modes_flip` (300 s) while iterating; the check runs them whole. `a_ring_round_trip_costs_about_half_an_exit` (the lane crate's engine tests) times the ring against an exit in batches of 2,000 trips (a trip is about ten counter ticks), asserts a ring round trip is under 0.55 of an exit (it measures about half: about 435 ns against 1,040 ns, means of 10 runs, ratio 0.42-0.49 in 10 runs alone), and needs a quiet machine: the check skips it in every parallel run and runs it on its own, 3 times, once the 1-minute load average is under 4. `WASMKERNEL_TEST_LANE_RINGS` (`auto`, `off` or `on`; unset means `off`, exits only, the default) sets the lane's ring mode for the machine tests and the lane crate's engine tests that ask for none, so each suite runs in every mode; tests of the switch rule or of rings ask for `auto` or `on` themselves. The crossing tests also need `WASMKERNEL_TEST_NODE` (a node binary) with `UNKERNEL_DIR` (Node's CLI restores a save made on the lane) and `WASMKERNEL_TEST_LANE_SNAPSHOTS` (a folder with Node's `smp1-console.kwsnap` and `smp2-console.kwsnap`: set R's `smp.wasm` on 1 and 2 CPUs, base.cpio's shell with `X=kept`, as Node's console saves of `UNKERNEL_TEST_NODE_SNAPSHOTS`). The sandbox's `a_sandbox_fork_falls_back_while_the_vm_is_held` needs `WASMKERNEL_TEST_SET` to be set R; with set Q it prints `has no lane support`.

The lane's suites alone, under the CPU lock (the first needs the variables above; the lane crate's engine tests run on an arm64 Mac only):

```
WASMKERNEL_TEST_STRESS_SECS=30 cargo +stable test -p wasmkernel --lib lanetest:: -- --show-output --test-threads=1
cargo +stable test -p wasmkernel-lane
```

Run both again with `WASMKERNEL_TEST_LANE_RINGS=auto`: unset, they cover exits only, but for the tests that ask for rings.

The Golem tool `integrations/golem-compute` is its own workspace. From its folder:

```sh
cargo +stable fmt --check
cargo +stable clippy --all-targets -- -D warnings
cargo +stable clippy --target wasm32-wasip2 --release -- -D warnings
cargo +stable test --lib
cargo +stable build --target wasm32-wasip2 --release
```

`--all-features` turns on `zstd` and `wash-runtime-features`, so the tests
and clippy see the build that wash-runtime makes; the first clippy line checks the
build without them. `cargo test` also runs the two test binaries of the
guest-panic proof, `crates/wasmkernel/tests/guest_panic.rs` and
`crates/wasmkernel/tests/guest_panics_repeated.rs` (with `crates/wasmkernel/tests/common/mod.rs`), beside the
library's tests and `crates/wasmkernel/tests/cli.rs`; they print `skipped: set
UNKERNEL_TEST_SMP_KERNEL` without a kernel (and a skip line without
`initramfs/base.cpio` beside it).

Then kwtest and abitest on the host, from an unkernel checkout after a source build
(`base-test.cpio` exists only there), as testing.md's kernel row:

```sh
target/release/wasmkernel --timeout 600 --kernel vendor/build/bundle/unkernel.wasm --initrd base-test \
  --append "console=hvc0 rdinit=/usr/bin/kwtest" </dev/null    # kwtest: 0 failure(s), exit 0; again with --no-jit
```

and the same with `rdinit=/usr/bin/abitest` (`--timeout 300`). With the
JIT on a fast machine kwtest's `vregs` check can fail with "never
preempted" (its spinning child ends before a timer tick); Node fails it
the same way there. kwtest's vsock row passes with the device (a connect
to a host port nobody listens on is reset) and with `--no-vsock` (the
connect fails with ENODEV).
`UNKERNEL_TEST_KERNEL=<bundle> cargo test --release` also boots a real
kernel to the shell, with and without the JIT, and runs `{sync}` on a
data disk at 1, 2 and 4 CPUs and with JIT resets between and after the
syncs; with `UNKERNEL_TEST_IMAGES` (a folder with `alpine.erofs`,
`debian.erofs` and `ro.ext4`) it boots Alpine and Debian from files and
over HTTP, keeps a file on the data disk across runs, drops `--snapshot`
writes, and mounts a read-only disk. With the network the guest gets its
lease, fetches from the host through 10.0.2.2 and through a Wisp server,
looks up `localhost`, gets a UDP echo and a refused connect, and its open
connections end at power off; with `--no-net` it has no `eth0`. On the
guest channel, which needs `UNKERNEL_TEST_KERNEL` alone (the base shell
has busybox's `nc` and `kwbox vsock`), the guest's connect to a
host port nobody listens on is reset, and fails with ENODEV without the
device. `exec` runs `uname`, a script with both streams and its exit code,
300 KiB through `cat`, and a program that is not there (EREMOTE, stage
exec, ENOENT); a run timeout ends a program that ignores its stdin, and
the hangup ends it in the guest. 70 guest connects to a held host port
meet the closed cap of 64. A host writer to a program that reads nothing
stays within its pipes, and `close()` ends that program. `connect`
reaches `nc`'s echo, and a port nobody listens on is ECONNREFUSED; a
forward reaches a guest server; two ptys have their own sizes; and
`attach` takes a detachable session over, replays its output, attaches
without the replay, and refuses an unknown id. The tests never reach the
internet: HTTP and Wisp go to servers of their own on 127.0.0.1, and the
only real lookup is `localhost`.

The mount tests run a real kernel too, with `UNKERNEL_TEST_KERNEL` alone:
`mounts::tests::mounts_on_the_real_kernel` mounts a `MemFs`, reads a file
through the guest's `cat`, finds the mount's `/proc/mounts` line
(`kw9p:fs1 /m 9p`), is refused over a file and over an existing mount
point, sees EBUSY from `unmount` while a shell stands in the mount, and
unmounts after it ends;
`mounts::tests::boot_mounts_and_the_gate_on_the_real_kernel` starts a
machine with a boot mount and reads its file with the first `exec`, which
waits at the gate; and
`cargo test --release --test cli a_mount_flag_shares` runs the binary
with `--mount` and a script in the guest (it needs the bundle in the
checkout and sets `UNKERNEL_CACHE_DIR` to a folder of its own). The Linux
half of `HostDir`'s tests needs a Linux host (`cargo test` there):
`openat2`, `O_PATH` with `fchmodat`, the FIFO and the name that is not
UTF-8.

The tests of the rest of the guest channel need `UNKERNEL_TEST_KERNEL`
alone and print `skipped: set UNKERNEL_TEST_KERNEL` without it.
`commands::tests::host_commands_on_the_real_kernel` registers a
boot command behind the gate and one with `add_command`, runs them from
the guest's shell with stdin and stderr, and sees `remove_command` unlink
one. `cargo test --release --test cli shm_lets_kwtest_check_kwshm` runs the
binary with `--shm` on `base-test.cpio` (it must stand beside the bundle:
`../initramfs/base-test.cpio` from the kernel's folder) and needs kwtest's
`ok   kwshm: export id` line and `kwtest: 0 failure(s)`; without `--shm`
kwtest skips its kwshm row. `wasi_runs_a_program_from_the_console` runs
`--wasi` with a small wat module that the guest's console writes and
executes (its `hi` and exit status 42 come back through kwwasi), and
`wasi_with_no_vsock_is_refused_by_the_binary` needs no kernel. WASI
programs' threads, the kill and the reaper are tested against
`FakeKwwasi` (`wasitest.rs`); the shm device against `FakeKwshm` and host
commands against `FakeKwcmd`.

Item 7's real-kernel tests run against two kernel sets, since the host
must work with the bundle before upstream's main 8a09fc1 and after it. Set
O is the older bundle (the checkout's before the catch-up, with item 5's
SMP kernels), set N is the 8a09fc1 build, whose bundle has `base-test.cpio`
in `../initramfs/`. The variables `UNKERNEL_TEST_KERNEL`,
`UNKERNEL_TEST_SMP_KERNEL`, `UNKERNEL_TEST_SMP_BUNDLE`,
`UNKERNEL_TEST_NODE_SNAPSHOTS` and `UNKERNEL_TEST_IMAGES` are item 6's; two
are new and print `skipped: set NAME` without them:
`UNKERNEL_TEST_NODE_PROFILE` (a folder with Node's `up-profile.kwsnap`,
`smp2-profile.kwsnap` and `profile.json`: a restore turns the profiler off)
and `UNKERNEL_TEST_GUEST_BIN` (a folder with `ws-echo`, the guest server the
WebSocket tests talk to). A run per set is the check of a change that touches
the kernel's contract.

Set Q is upstream's main d972500 with the D7 fix (`kw_ipi_stop`
yields; version `d972500+d7.1`; `SET_Q`, kept for comparison tests; the pinned set is
set R, `SET_R`):
`bundle/unkernel.wasm`,
`initramfs/base.cpio`, `initramfs/base-test.cpio`, `smp.wasm`,
`alpine.erofs`, `SHA256SUMS` and `SET.md`. The guest-panic tests pass only
on it (a kernel without the fix leaves a CPU parked, Many CPUs). Its
environment:

```sh
Q=<the set's folder>
export UNKERNEL_TEST_KERNEL=$Q/bundle/unkernel.wasm
export UNKERNEL_TEST_SMP_KERNEL=$Q/smp.wasm
export UNKERNEL_TEST_SMP_BUNDLE=$Q/bundle/unkernel.wasm
export UNKERNEL_TEST_NODE_SNAPSHOTS=<a folder of Node's snapshots made on Q>
export UNKERNEL_TEST_NODE_PROFILE=$UNKERNEL_TEST_NODE_SNAPSHOTS
export UNKERNEL_TEST_IMAGES=<a folder with alpine.erofs, debian.erofs, ro.ext4>
export UNKERNEL_TEST_GUEST_BIN=<a folder with ws-echo>
cargo +stable test --release --all-features -- --test-threads=2
```

The lane's test guests are small static aarch64 Linux programs in
`crates/wasmkernel/tests/lane-guests` (`guest.h` and one C file each).
`sh crates/wasmkernel/tests/lane-guests/build.sh OUT [UNKERNEL]` builds
them into OUT with `CC`, any aarch64-linux-musl C compiler (default
`zig cc -target aarch64-linux-musl -mcpu=generic`); given an unkernel tree
at the set's revision it also builds kwemu's A64 guests into `OUT/a64`
with unkernel's flags, which are clang's, and with `clearcache.c` (Zig
0.16's `__clear_cache` has no DSB after IC IVAU, so a rewritten
instruction can run stale on a real CPU). Then:

```sh
export WASMKERNEL_TEST_LANE_GUESTS=OUT
export WASMKERNEL_TEST_SET_Q=<set Q's folder>
export WASMKERNEL_TEST_NODE=<a node binary> UNKERNEL_DIR=<an unkernel checkout>
export WASMKERNEL_TEST_LANE_SNAPSHOTS=<a folder of Node's saves of set R's smp.wasm>
export WASMKERNEL_TEST_STRESS_SECS=30    # optional, while iterating
```

Two tests are load-sensitive (kwtest's timing checks under load, a JIT rewrite
seen across CPUs or a move of a busy thread:
`machine::tests::kwtest_passes_on_2_and_4_cpus` and
`resettest::kwtest_passes_across_resets`): on a busy machine they can fail
once and pass alone. A test that counts threads settles first (a warm-up
machine makes the threads wasmtime keeps for the process, and the count
must hold for 500 ms). The routes and the name policy are tested with
frames on the stack and a fake or loopback backend, and on the real kernel
(`nettest.rs`: routed HTTP, a routed transfer across a JIT reset, routes
after a restore, and a name policy fed Node's ClientHello); the WebSocket
tests boot the real kernel with `ws-echo` (also across a JIT reset); the default user's warning runs against an image
without the account (the test writes its bytes itself); a restore from
Node's profiling snapshots checks that sampling is off; the late bring-up
is covered at 1, 2 and 4 CPUs. 8 and 16 CPUs run only at the end of the
program, on a quiet machine.
