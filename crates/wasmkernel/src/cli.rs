// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The command line: the flags, the `--input` script and the usage text.

use std::net::SocketAddr;
use std::path::{Component, Path, PathBuf};
use std::sync::Arc;
use std::time::Duration;

use wasmkernel::{
    CpuEngine, DataArg, Distro, ForwardSpec, HostDir, Initrd, MountOptions, MountSpec, Net,
    NetBackendKind, Options, RingMode, Shm, Snapshot, Swap, Vsock, WasiOptions, disk_of, is_name,
    normalize_mount_path,
};

pub(crate) const USAGE: &str = r#"Usage: wasmkernel [kernel.wasm | --kernel kernel.wasm]
       [--distro NAME|FILE|URL|none] [--disk FILE|URL[:ro]]... [--data FILE]
       [--data-template TPL] [--snapshot] [--initrd none|NAME|FILE]
       [--append "cmdline"] [--user NAME] [--aslr] [--mem MiB]
       [--timeout seconds] [--zram[=MiB] | --zswap[=MiB]] [--input "text"]
       [--input-delay seconds] [--size COLSxROWS]
       [--no-net | --net-wisp URL] [--net-mtu N]
       [--no-vsock] [--forward HOSTPORT:GUESTPORT]...
       [--mount HOSTDIR:GUESTPATH[:ro]]... [--shm] [--wasi]
       [--cpus N] [--no-jit] [--stats] [--jit-budget N] [--no-jit-reset]
       [--cpu-engine kwemu|auto|native] [--lane-check]
       [--lane-rings auto|off|on] [--restore FILE] [--help]

Boots the unkernel kernel (Linux as one wasm module) on wasmtime, on one CPU by default,
with the console on stdio. With no arguments it boots Alpine; Ctrl-] quits.
The flags mean what they mean in js/cli.ts; the differences are at the end.

The kernel (the first argument, or --kernel) is a bundle (the kernel with its
base initramfs, command line and data disk template) or a plain build with
--initrd. Without it, it is vendor/build/bundle/unkernel.wasm when the current
directory has it or is a source checkout, else the kernel of the GitHub
release, downloaded once. --initrd replaces the initramfs: a file, none, or a
NAME, which is vendor/build/initramfs/NAME.cpio under the current directory
(base, base-test); the bundle's command line is then not used ("console=hvc0
rdinit=/init" unless --append is given). --append replaces the command line,
--user NAME appends kw.user=NAME to it. --mem is the guest memory (default 512).

New bundles boot with the guest's address-space layout randomisation off (their
initramfs writes 0 to kernel.randomize_va_space); --aslr turns it on (Linux's
default, 2) by appending kw.aslr=1 to the command line. Older bundles ignore it.

--zram gives the guest swap on zram (/dev/zram0, compressed with lz4; the base
initramfs sets it up with kw.zram=): half of --mem, or --zram=MiB. It takes
memory only for what is swapped out, at about half its size. --zswap instead
gives it a swap file on the data disk (--data; /data/swapfile) of --mem, or
--zswap=MiB, behind zswap, which keeps swapped pages compressed in memory and
writes those it evicts to the file (zswap.enabled=1 kw.swapfile=).

--distro picks the distro image, attached read-only as /dev/wda before any
--disk and --data: alpine (the default) or debian, none (the base shell:
busybox and the kw tools), an erofs or ext4 image FILE labelled kwroot, or an
http(s) URL served with Range support. A NAME is vendor/build/distro/NAME.erofs
(or NAME.ext4) under the current directory; outside a source checkout, when
that is missing, it is downloaded on first use from the GitHub release
(checked against its distros.json), kept in ~/.cache/unkernel
($XDG_CACHE_HOME/unkernel; a folder under the temporary directory when that
cannot be made or written; UNKERNEL_CACHE_DIR overrides it) and used from
there without the network (UNKERNEL_RELEASE_URL replaces the release; its
indexes are read on each run; XDG_CACHE_HOME and HOME count only when they
are absolute). With --initrd, --append or --disk there is no default distro.

--disk attaches a disk (after the distro: /dev/wda, wdb, ...; repeatable): an
image file, read and written in place, or an http(s) URL served with Range
support (writes kept in memory); :ro attaches it read-only. With a disk and no
--distro or --initrd it boots "root=/dev/wda rw" without an initramfs.
--data FILE attaches the persistent data disk (the base mounts it at /data)
after the others. A missing FILE is created (sparse) from --data-template,
else the kernel's bundled template, else vendor/build/disk/kwdata.kwsparse.gz.
--snapshot keeps the guest's writes to image files in memory (discarded at
exit).

Networking (a user-mode NAT of TCP and UDP over host sockets) is on by
default: --no-net disables it, --net-mtu N sets the MTU handed out by DHCP.
The guest is 10.0.2.15, gateway 10.0.2.2 (= host 127.0.0.1), DNS 10.0.2.3.
--net-wisp URL sends the guest's TCP and UDP through a Wisp server instead
(ws:// or wss://; http:// and https:// stand for them, as in Node).

The guest has a vsock device (kwvsock: AF_VSOCK, guest CID 3, host CID 2):
the guest's kwtty serves terminals, programs and TCP connects over it.
Nothing listens on the host, so guest connections to CID 2 are refused.
--no-vsock leaves it out: the guest has no vsock transport (connect() fails
with ENODEV). --forward HOSTPORT:GUESTPORT listens on the host's
127.0.0.1:HOSTPORT and connects each connection to the guest's
127.0.0.1:GUESTPORT (repeatable), e.g. --forward 8000:80 for a web server in
the guest: through kwtty over vsock, not the network, so it works with
--no-net too, and it needs vsock. Half-closes pass through; a refused guest
port resets the host connection.

--mount HOSTDIR:GUESTPATH[:ro] (repeatable) mounts a host folder in the guest:
the folder is served over 9p on vsock and the guest's kw9p mounts it once
kwtty answers (it needs vsock). :ro makes it read-only (:rw, the default,
is accepted). Each guest write(2) reaches the host as it happens; host
changes show in the guest within 1 s. Files show as uid and gid 1000's (the
distro images' user); symlinks stay symlinks and are never followed on the
host. The folder must exist: otherwise the run ends with exit 1 before the
kernel is read.

--wasi (prototype) runs the guest's WASI programs (wasm32-wasi .wasm files,
preview 1 or 0, executable, run by path; wasi-threads too) on this host's
wasm engine, each in a thread of its own (one per wasm thread): the guest's
binfmt_misc hands them to kwwasi (/usr/lib/kw/kwwasi, a link to kwbox), which
talks to the host over vsock port 1021 and does the program's file and socket
I/O in the guest, as that process; killing kwwasi ends the program. It needs
vsock, and kwwasi registered in the guest (the kw layer's /usr/lib/kw/rc does
it at boot, also in the base shell). A program is compiled at its first run in
the machine (no disk cache). A killed program's threads that wait in
memory.atomic.wait are woken to end; one still parked 5 s after the kill is
left running, counted and logged.

--shm gives the guest kwshm (/dev/kwshm: guest programs export shmem files to
the host, which reads and writes their pages in place; the SDK's vm.shm). The
CLI itself opens nothing; it is there for kwtest's checks. Without it there is
no /dev/kwshm.

kwemu's JIT tier is offered by default; --no-jit runs the interpreter only.
--jit-budget N lets the host compile N JIT modules (the default keeps JIT
code under about 1 GiB). Then the host restarts the kernel's code from a
copy of its memory, which frees them (a JIT reset; one log line), and counts
again; --no-jit-reset leaves later code on the interpreter instead. --stats
prints the counters at exit, with disks and a network also theirs, with the
vsock device a "[host] vsock:" line, and the JIT resets on the "[host] jit:"
line.

--cpu-engine picks what runs the guest's user code: kwemu (the default),
native or auto. native is the native lane: user code runs on this host's
CPU in a Hypervisor.framework VM while the kernel keeps every decision. It
needs arm64 macOS with LSE, a kernel built for it (set R: it probes
wasm_driver_wkcpu_init) over a shared memory, a free VM (one machine per
process has it), and this program signed with the hypervisor entitlement
(scripts/macos-sign-run.sh signs it; a plain cargo build does not). A
bundle gives the SMP kernel from its patch, also on one CPU; a restore
takes the kernel its snapshot names, so such a save restores from the same
bundle on any engine. When the lane cannot run, native ends the start with exit 1 and
"native lane: WHY"; auto runs kwemu instead, with "[host] native lane: off
(WHY); kwemu runs user code". --lane-check compares the lane's shadow tables
with the kernel's page tables at every entry (slow; for tests). --lane-rings
picks how the lane's CPUs reach the kernel: auto (the default) moves a CPU
with many events to a polled ring, which takes a second host core, and back
when it computes or waits; off keeps every CPU on exits; on keeps every CPU
on rings, each holding its second core even while idle (tests,
measurements). --stats adds a "[host] lane:" line.

Interactive when stdin is a terminal (raw mode; Ctrl-] quits). With --input,
the text is typed into the console (\n = Enter, ^C = Ctrl-C, {N} = pause N
seconds, {sync} = ask the guest to sync: it writes back all file systems and
flushes its disks, and the time to the block flush is logged), --input-delay
seconds after the kernel has started; otherwise a piped stdin is the console
input. The console gets the window size of stdout when it is a terminal and
follows its resizes; --size COLSxROWS sets a fixed size instead. --timeout
stops the machine that many seconds after the kernel has started (loaded,
compiled and instantiated). --cpus N runs the SMP kernel on N CPUs (1 to 32
asked, at most 16 run): with a bundle that carries the SMP patch the host
derives that kernel, as js/cli.ts does. More CPUs than the host has threads
boot with a warning. --stats adds a "[host] jit cpuN:" line per CPU.

Exit codes: 0 power off (or Ctrl-]), 1 halt or boot failure, 2 restart,
124 --timeout, 129/130/131/143 SIGHUP/SIGINT/SIGQUIT/SIGTERM, 253 kernel
panic, 254 wasm trap, 255 host error or a refused flag.

Where this host differs from js/cli.ts:
- --mem defaults to 512 (2048 in js/cli.ts).
- A flag it lacks, a bad value, a flag given twice, more than 16 disks,
  --input-delay without --input, --data "" and --distro "" exit 255.
- SIGHUP, SIGINT, SIGQUIT and SIGTERM exit 129, 130, 131 and 143.
- The source checkout is the current directory, also for --initrd NAME.
- Outside a checkout the default kernel and the images come from the
  release: UNKERNEL_RELEASE_URL, else the one this host was built for, else
  the newest, looked up once and kept in the cache's "latest".
- The cache's folders and files must be ours or root's (the temporary
  folder ours) and not writable by the group or others: such a folder ends
  the run, also a home cache that js/cli.ts would swap for the temporary
  folder, and such a file is downloaded again. A home cache that cannot be
  written (one of root's) is still read first; a file it lacks goes to the
  temporary folder, which later runs read next.
- HTTP connects and reads time out after 30 s.
- An unreadable FILE.kwsnap refuses the disk; --data F:ro with an existing F
  attaches F read-only.
- Disk requests are checked more strictly; FLUSH on macOS has no fallback
  where F_FULLFSYNC fails.
- --net-mtu outside 1 to 65535, and a --net-wisp URL that is not ws://,
  wss://, http:// or https:// or has no host or a port over 65535, exit 255,
  also with --no-net. --stats adds a "[host] net:" line.
- Frames for the guest wait in a queue of 16 MiB: past it they are dropped
  and TCP waits. At most 256 DNS lookups are in flight; more get SERVFAIL.
- With --net-wisp, data to the server waits while 1 MiB is unsent, the
  WebSocket is not read while 4 MiB waits for the guest, a message over 4 MiB
  ends it, and wss:// trusts the bundled Mozilla roots only.
- A bad --forward and --forward with --no-vsock exit 255 (js/cli.ts: 1). A
  forward port that is taken ends the start with exit 1 and "[host] kernel
  exited: cannot forward 127.0.0.1:H to guest port G: ..." (js/cli.ts:
  "[host] --forward H:G: ...").
- The guest channel has caps where js/cli.ts has none: 1,024 vsock
  connections, 256 connections per --forward (one past it is reset), queues
  of 16 MiB each way and 256 KiB per stream. --stats adds a "[host] vsock:"
  line.
- A forwarded client that ends its sending side before the guest answers,
  having sent nothing, is reset.
- --wasi with --no-vsock exits 255 (js/cli.ts: 1). Its program threads are
  host threads (js/cli.ts: workers), at most 256, and its module cache keeps
  16 modules in 512 MiB. A program's memory has no cap beyond wasm32's 4 GiB.
  Modules are compiled by Cranelift at their first run, with no pool of idle
  threads and no disk cache. A module that defines its own shared memory, or
  has a 64-bit memory, exits 126. The CLI prints no WASI statistics at exit.
- Poll sleeps of a WASI program are exact nanoseconds (js/cli.ts: rounded up
  to milliseconds), and a pointer outside its memory is EFAULT.
- --shm opens nothing itself. A shm call that waits for the kernel more than
  10 s is ETIMEDOUT; a queue of 1,024 requests bounds the device.
- A --forward listens with a backlog of 128 (js/cli.ts: 511). An accept
  error (such as EMFILE) is not logged and waits for the next client
  (js/cli.ts: "[host] forward H: ...").
- A bad --mount value, --mount with --no-vsock and a missing value exit 255
  (js/cli.ts: 1; for a missing value it prints this host's "needs a value"
  line). A guest path given twice exits 255 with "--mount: the guest path P
  is given twice" (js/cli.ts keeps the first folder and logs "already
  mounted by this SDK"). A folder that cannot be opened for another reason
  than not being a folder exits 1 before boot with "[host] --mount: cannot
  open DIR: ERR" (js/cli.ts finds it at the guest's first request).
- A directory on a mounted path that a host program swaps for a symlink
  answers ESTALE in the guest, where js/cli.ts would follow the link out of
  the folder. A FIFO or socket opened for writing answers EPERM (ENXIO in
  js/cli.ts), so it never blocks. A name change of the folder itself (the
  mount's root) answers EBUSY. A mode change on a symlink is ignored, as in
  js/cli.ts; on Linux with an old glibc or without /proc it answers
  EOPNOTSUPP. A time the guest does not set is left alone, and times keep
  nanoseconds. Error texts name the guest path, never the host's.
- A mount's host calls run on up to four threads (js/cli.ts: on its one
  thread), so one slow call does not hold up the others.
- The host also raises the vsock interrupt when the guest reads the clock;
  UNKERNEL_VSOCK_CLOCK_HOOK=0 turns that off.
- --cpus 0 and --cpus 33 exit 255 (js/cli.ts: 1); --cpus takes decimal digits
  only; --smp is refused (js/cli.ts ignores flags it does not know); --cpus
  does not imply --worker (there is no worker mode). The warning for more
  CPUs than host threads names std::thread::available_parallelism().
- A flag or --input token that js/cli.ts runs and this host lacks (the list
  at the end) exits 255 with "[host] --NAME: this host does not have it yet"
  before anything starts (js/cli.ts has these; it ignores flags it does not
  know).
- The JIT offers bit 10 (the wide multiplies kwemu's UMULH and SMULH use),
  which wasmtime has; on Node 24 it is off.
- The JIT budget (--jit-budget) is for the whole machine, not per CPU.
- A one-CPU --restore from a bundle takes the SMP kernel the snapshot's
  banner names, on every engine including kwemu; js/cli.ts picks the UP
  kernel there and refuses (it needs --kernel smp.wasm).
- --cpu-engine, --lane-check and --lane-rings are this host's (js/cli.ts
  runs user code on kwemu); --lane-check or --lane-rings without
  --cpu-engine auto or native exits 255.
- At the JIT budget the host restarts the kernel's code from a copy of its
  memory (js/cli.ts has no budget: V8 collects JIT code); --no-jit-reset
  runs later code on the interpreter instead.
- The other CPUs end at stop points (also their clock reads), not by
  terminating a worker; after a kernel panic too. A kernel without the D7
  fix (every upstream build; ours from 17d2448+d7.1) parks them there until
  the process exits: "[host] CPU N did not stop within 2 s; left running".
- A kernel that is not SMP, or whose memory is not shared, runs on one CPU
  with a line. A bundle's SMP patch that fails ends the boot with exit 1.
- A restore that a check refuses (CPUs, mounts, disks, devices, kernel
  build) exits 1 with "[host] kernel exited: snapshot: ... (code 1)"
  (js/cli.ts: "[host] boot failed: BootError: snapshot: ..." and a stack). A
  snapshot file that cannot be read exits 1 with "[host] cannot load the
  snapshot FILE: ..." and Rust's io text ("No such file or directory (os
  error 2)", js/cli.ts: "ENOENT: ..."). A cut-short or corrupt file gives a
  "snapshot: ..." text, and a 64-bit memory snapshot is refused.
- The network's MAC is always compared at a restore (js/cli.ts compares one
  only when it is given); the default MAC is js/cli.ts's, so its files cross
  both ways. A save with --mount works at any number of CPUs (js/cli.ts
  refuses it with SMP, which runs in a worker).
- The exit waits for the queued {save=} writes once the machine has ended,
  also after a --timeout; the 2 s grace exit (a kernel that reaches no stop
  point) does not wait.
  The MiB of the "[host] snapshot:" line round half to even (js/cli.ts: up).
- Past the JIT budget the host resets the kernel's code on its own (see
  --jit-budget); each reset prints the guest's line "random: crng reseeded
  due to virtual machine fork" and one "[host] jit reset:" line, and a park
  that fails prints a "[host] jit reset:" line too.

Snapshots: {save=FILE} in --input saves the running machine to FILE and lets
it run on, {suspend=FILE} saves it and stops it (exit 0, no clean shutdown;
when FILE cannot be written within 600 s, the machine runs on and FILE stays as
it was; a stop while it writes FILE gives it up, with the stop's exit code),
and --restore FILE resumes one instead of booting, with the same kernel (the
snapshot carries the memory size; --mem, --zram, --zswap, --initrd and
--append do not apply) and the same devices (--shm, --no-vsock and --no-net as
when it was saved), on as many CPUs (--cpus defaults to the snapshot's; another count is refused).
--mount directories survive, with the guest's open files on them: pass the same
--mount options again. Other vsock sessions (--forward connections) and the
guest's TCP connections do not survive a restore: the guest's ends are reset.
Disks are not copied: pass the same --disk and --data images, unchanged; the
distro image is the one the snapshot names unless --distro is given. A restore
refuses a disk that was written after the snapshot (by the guest running on
after {save}, a later boot, or another program), and the first write after a
restore makes the snapshot unrestorable. A writable image FILE gets a
FILE.kwsnap with its write generation when a snapshot first includes it.

These flags and tokens of js/cli.ts are refused (exit 255) until a use needs
them: --display, --gpu, --sound, --sound-wav, --sound-in, --sound-in-wav,
--camera, --serial, --bluetooth, --usb, --profile*, --worker, --tailscale*, and
{fb=} {key=} {rel=} {btn=} {wheel=} {abs=} {abtn=} {awheel=}.
"#;

/// What `main` runs: the boot options and what the CLI does around the boot.
pub(crate) struct Cli {
    pub opts: Options,
    /// Seconds; None also for 0, as in js/cli.ts.
    pub timeout: Option<f64>,
    /// The `--input` script, which `parse_input_script` accepted; None also for an empty one.
    pub input: Option<String>,
    pub input_delay: f64,
    /// `--size COLSxROWS`.
    pub size: Option<(u16, u16)>,
    /// The `--mount` flags, in order; `open_mounts` turns them into boot mounts.
    pub mounts: Vec<MountArg>,
    /// `--restore FILE`; `main` reads it before anything else.
    pub restore: Option<PathBuf>,
    /// A restore without `--distro`: the distro is the snapshot's (`restore_distro`).
    pub distro_from_snapshot: bool,
}

/// One `--mount HOSTDIR:GUESTPATH[:ro|:rw]`.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct MountArg {
    pub dir: PathBuf,
    pub path: String,
    pub read_only: bool,
}

pub(crate) enum Parsed {
    Run(Box<Cli>),
    Help,
    Refused(String),
}

/// One step of an `--input` script.
#[derive(Debug, PartialEq)]
pub(crate) enum Step {
    Send(Vec<u8>),
    Wait(f64),
    /// `{sync}`: ask the guest to sync, and log the time to the block flush.
    Sync,
    /// `{save=FILE}`: save a snapshot and run on.
    Save(PathBuf),
    /// `{suspend=FILE}`: save a snapshot and stop.
    Suspend(PathBuf),
}

/// Flags of js/cli.ts that this host does not have yet.
const NOT_YET: &[&str] = &[
    "bluetooth",
    "camera",
    "display",
    "gpu",
    "profile",
    "profile-hz",
    "profile-insns",
    "profile-root",
    "serial",
    "sound",
    "sound-in",
    "sound-in-wav",
    "sound-wav",
    "tailscale",
    "tailscale-accept-routes",
    "tailscale-authkey",
    "tailscale-exit-node",
    "tailscale-hostname",
    "tailscale-login-server",
    "tailscale-rewrite",
    "tailscale-state",
    "usb",
    "worker",
];

/// "WHAT: this host does not have it yet"
fn not_yet(what: &str) -> String {
    format!("{what}: this host does not have it yet")
}

/// The `{NAME=...}` tokens of js/cli.ts's `--input` that this host does not have yet.
const NOT_YET_TOKENS: &[&str] = &["fb", "key", "rel", "btn", "wheel", "abs", "abtn", "awheel"];

/// The tokens that take a snapshot.
const SNAPSHOT_TOKENS: &[&str] = &["save", "suspend"];

/// js/cli.ts's warning for more CPUs than host threads, with `std::thread::available_parallelism()`.
pub(crate) fn cpus_warning(cpus: u32, threads: usize) -> Option<String> {
    (cpus as usize > threads).then(|| {
        format!(
            "[host] warning: {cpus} CPUs on {threads} host CPU thread{} (std::thread::available_parallelism()): the CPUs take turns, and waits for another CPU (IPIs, TLB shootdowns) get slow",
            if threads == 1 { "" } else { "s" }
        )
    })
}

/// `args` without the program name.
pub(crate) fn parse_args(args: &[String]) -> Parsed {
    // As in js/cli.ts: --help or -h anywhere.
    if args.iter().any(|a| a == "--help" || a == "-h") {
        return Parsed::Help;
    }
    match parse(args) {
        Ok(c) => Parsed::Run(Box::new(c)),
        Err(m) => Parsed::Refused(m),
    }
}

/// Sets a value that may be given once: a second one would be ignored.
fn once<T>(slot: &mut Option<T>, v: T, what: &str) -> Result<(), String> {
    if slot.is_some() {
        return Err(format!("{what} is given twice"));
    }
    *slot = Some(v);
    Ok(())
}

/// A whole number written with digits only.
fn count<T: std::str::FromStr>(v: &str) -> Option<T> {
    let digits = !v.is_empty() && v.bytes().all(|b| b.is_ascii_digit());
    digits.then(|| v.parse().ok()).flatten()
}

/// Seconds that a `Duration` can hold.
fn seconds(v: &str) -> Option<f64> {
    let s: f64 = v.parse().ok()?;
    (s >= 0.0 && Duration::try_from_secs_f64(s).is_ok()).then_some(s)
}

fn initrd_of(v: &str) -> Result<Initrd, String> {
    Ok(match v {
        "" => return Err("--initrd needs none, a NAME or a FILE".into()),
        "none" => Initrd::None,
        // A bare NAME (no "/" or ".") is an image of a source checkout, as in js/cli.ts.
        _ if v.contains(['/', '.']) => Initrd::File(v.into()),
        _ => Initrd::File(PathBuf::from("vendor/build/initramfs").join(format!("{v}.cpio"))),
    })
}

/// `--distro V` (js/cli.ts:426-451): none, a URL, a NAME unless a file has that name, else a FILE.
fn distro_of(v: &str, exists: impl Fn(&str) -> bool) -> Distro {
    match v {
        "none" => Distro::None,
        _ if v.starts_with("http://") || v.starts_with("https://") => Distro::Url(v.into()),
        _ if is_name(v) && !exists(v) => Distro::Name(v.into()),
        _ => Distro::file(v),
    }
}

/// `--forward HOSTPORT:GUESTPORT` (js/cli.ts:590-600), on the host's 127.0.0.1.
fn forward_of(v: &str) -> Result<ForwardSpec, String> {
    let port = |p: &str| count::<u16>(p).filter(|&p| p > 0);
    let (h, g) = v.split_once(':').unwrap_or_default();
    match (port(h), port(g)) {
        (Some(h), Some(guest_port)) => Ok(ForwardSpec {
            host: SocketAddr::from(([127, 0, 0, 1], h)),
            guest_port,
        }),
        _ => Err(format!(
            "--forward HOSTPORT:GUESTPORT (ports 1 to 65535), not {v:?}"
        )),
    }
}

/// `path.resolve`: `p` against `cwd`, with "." and ".." parts and repeated "/" removed.
fn resolve(p: &str, cwd: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for c in cwd.join(p).components() {
        match c {
            Component::ParentDir => {
                out.pop();
            }
            Component::CurDir => {}
            c => out.push(c),
        }
    }
    out
}

/// `path.relative(cwd, p) || p` (js/cli.ts `rel`), for the lines that name a folder.
fn rel(p: &Path, cwd: &Path) -> String {
    let (a, b): (Vec<_>, Vec<_>) = (cwd.components().collect(), p.components().collect());
    let same = a.iter().zip(&b).take_while(|(x, y)| x == y).count();
    let mut parts = vec![".."; a.len() - same];
    let rest: Vec<_> = b[same..]
        .iter()
        .map(|c| c.as_os_str().to_string_lossy())
        .collect();
    parts.extend(rest.iter().map(|c| &**c));
    match parts.join("/") {
        r if r.is_empty() => p.to_string_lossy().into_owned(),
        r => r,
    }
}

/// `--mount HOSTDIR:GUESTPATH[:ro|:rw]` (js/cli.ts:569-588), matched as
/// `^(.+?):(\/[^:]*)(?::(ro|rw))?$`: the first ":/" that leaves a valid rest.
fn mount_of(v: &str, cwd: &Path) -> Result<MountArg, String> {
    let bad = || format!("--mount HOSTDIR:GUESTPATH[:ro], not {v:?}");
    let found = v.match_indices(':').find_map(|(i, _)| {
        let (dir, rest) = (&v[..i], &v[i + 1..]);
        let (guest, mode) = match rest.rsplit_once(':') {
            Some((g, m @ ("ro" | "rw"))) => (g, m),
            _ => (rest, ""),
        };
        let line_end = |c: char| matches!(c, '\n' | '\r' | '\u{2028}' | '\u{2029}');
        let ok = !dir.is_empty() && !dir.contains(line_end);
        (ok && guest.starts_with('/') && !guest.contains(':')).then_some((dir, guest, mode))
    });
    let (dir, guest, mode) = found.ok_or_else(bad)?;
    let path = normalize_mount_path(guest).map_err(|e| format!("--mount: {e}"))?;
    Ok(MountArg {
        dir: resolve(dir, cwd),
        path,
        read_only: mode == "ro",
    })
}

/// Opens each `--mount` folder (`HostDir::new`) as a boot mount, in flag order; the error is
/// the text of `main`'s exit-1 line.
pub(crate) fn open_mounts(m: &[MountArg], cwd: &Path) -> Result<Vec<MountSpec>, String> {
    m.iter()
        .map(|a| {
            if !a.dir.is_dir() {
                return Err(format!("--mount: {} is not a directory", rel(&a.dir, cwd)));
            }
            let fs = HostDir::new(&a.dir)
                .map_err(|e| format!("--mount: cannot open {}: {e}", rel(&a.dir, cwd)))?;
            Ok(MountSpec {
                path: a.path.clone(),
                fs: Arc::new(fs),
                opts: MountOptions {
                    read_only: a.read_only,
                    ..MountOptions::default()
                },
            })
        })
        .collect()
}

fn size_of(v: &str) -> Option<(u16, u16)> {
    let (c, r) = v.split_once('x')?;
    let (c, r) = (count::<u16>(c)?, count::<u16>(r)?);
    (c > 0 && r > 0).then_some((c, r))
}

fn parse(args: &[String]) -> Result<Cli, String> {
    let (mut kernel, mut initrd, mut append, mut user) = (None, None, None, None);
    let (mut mem, mut timeout, mut input, mut delay) = (None, None, None, None);
    let (mut size, mut budget, mut jit, mut stats) = (None, None, true, false);
    let mut jit_reset = true;
    let (mut disks, mut data, mut template) = (Vec::new(), None, None);
    let (mut distro, mut snapshot) = (None, false);
    let (mut no_net, mut mtu, mut wisp, mut no_vsock) = (false, None, None, false);
    let (mut forwards, mut mounts) = (Vec::new(), Vec::<MountArg>::new());
    let (mut shm, mut wasi, mut aslr) = (false, false, false);
    let (mut cpus, mut restore) = (None, None);
    let (mut zram, mut zswap) = (None, None);
    let (mut cpu_engine, mut lane_check, mut lane_rings) = (None, false, None);
    let cwd = std::env::current_dir().unwrap_or_default();
    let mut rest = args.iter().enumerate();
    while let Some((i, a)) = rest.next() {
        if !a.starts_with('-') {
            // As in js/cli.ts, only the first argument can be the kernel.
            if i > 0 {
                return Err(format!(
                    "unexpected argument {a:?}: the kernel is the first argument, or --kernel FILE"
                ));
            }
            kernel = Some(PathBuf::from(a));
            continue;
        }
        let flag = a.strip_prefix("--").unwrap_or(a);
        let base = flag.split_once('=').map_or(flag, |(f, _)| f);
        if NOT_YET.contains(&base) {
            return Err(not_yet(&format!("--{base}")));
        }
        let mut value = |what: &str| match rest.next() {
            Some((_, v)) => Ok(v.as_str()),
            None => Err(format!("{a} needs a value: {a} {what}")),
        };
        match a.as_str() {
            "--kernel" => once(&mut kernel, PathBuf::from(value("FILE")?), "the kernel")?,
            "--initrd" => once(&mut initrd, initrd_of(value("none|NAME|FILE")?)?, a)?,
            "--append" => once(&mut append, value("\"cmdline\"")?.to_string(), a)?,
            "--disk" => disks.push(disk_of(value("FILE[:ro]")?, |p| Path::new(p).exists())),
            "--data" => match value("FILE")? {
                "" => return Err("--data needs a FILE".into()),
                v => once(&mut data, PathBuf::from(v), a)?,
            },
            "--data-template" => once(&mut template, PathBuf::from(value("TPL")?), a)?,
            "--user" => match value("NAME")? {
                "" => return Err("--user needs a NAME".into()),
                v => once(&mut user, v.to_string(), a)?,
            },
            "--mem" => {
                let v = value("MiB")?;
                let m = count::<u64>(v).filter(|&m| m > 0);
                let m = m.ok_or_else(|| format!("--mem MiB: a whole number above 0, not {v:?}"))?;
                once(&mut mem, m, a)?;
            }
            "--zram" | "--zswap" => {
                once(if a == "--zram" { &mut zram } else { &mut zswap }, None, a)?
            }
            _ if a.starts_with("--zram=") || a.starts_with("--zswap=") => {
                let (name, v) = a.split_once('=').unwrap_or_default();
                // As Node's Number(v) >= 1; a fraction is floored.
                let mib = v.parse::<f64>().ok().filter(|m| m.is_finite() && *m >= 1.0);
                let Some(mib) = mib else {
                    return Err(format!("{a}: {name} or {name}=MiB"));
                };
                let slot = if name == "--zram" {
                    &mut zram
                } else {
                    &mut zswap
                };
                once(slot, Some(mib as u64), name)?;
            }
            "--timeout" | "--input-delay" => {
                let v = value("seconds")?;
                let s = seconds(v)
                    .ok_or_else(|| format!("{a} seconds: a number of 0 or more, not {v:?}"))?;
                once(
                    if a == "--timeout" {
                        &mut timeout
                    } else {
                        &mut delay
                    },
                    s,
                    a,
                )?;
            }
            "--input" => {
                let v = value("\"text\"")?;
                parse_input_script(v)?;
                once(&mut input, v.to_string(), a)?;
            }
            "--size" => {
                let v = value("COLSxROWS")?;
                let s = size_of(v)
                    .ok_or_else(|| format!("--size COLSxROWS, such as 80x24, not {v:?}"))?;
                once(&mut size, s, a)?;
            }
            "--jit-budget" => {
                let v = value("N")?;
                let n = count::<u32>(v)
                    .ok_or_else(|| format!("--jit-budget N: a whole number, not {v:?}"))?;
                once(&mut budget, n, a)?;
            }
            "--restore" => match value("FILE")? {
                "" => return Err("--restore needs a FILE".into()),
                v => once(&mut restore, PathBuf::from(v), a)?,
            },
            "--snapshot" => snapshot = true,
            "--aslr" => aslr = true,
            "--no-jit" => jit = false,
            "--no-jit-reset" => jit_reset = false,
            "--stats" => stats = true,
            "--no-net" => no_net = true,
            "--no-vsock" => no_vsock = true,
            "--shm" => shm = true,
            "--wasi" => wasi = true,
            "--forward" => forwards.push(forward_of(value("HOSTPORT:GUESTPORT")?)?),
            "--mount" => {
                let m = mount_of(value("HOSTDIR:GUESTPATH[:ro]")?, &cwd)?;
                if mounts.iter().any(|o| o.path == m.path) {
                    return Err(format!("--mount: the guest path {} is given twice", m.path));
                }
                mounts.push(m);
            }
            "--net-mtu" => {
                let v = value("N")?;
                let m = count::<u16>(v).filter(|&m| m > 0);
                let m = m.ok_or_else(|| {
                    format!("--net-mtu N: a whole number from 1 to 65535, not {v:?}")
                })?;
                once(&mut mtu, m, a)?;
            }
            "--net-wisp" => {
                let v = value("URL")?;
                if NetBackendKind::wisp(v).is_none() {
                    return Err(format!(
                        "--net-wisp URL: a ws:// or wss:// URL (or http://, https://) with a host \
                         and a port up to 65535, not {v:?}"
                    ));
                }
                once(&mut wisp, v.to_string(), a)?;
            }
            "--distro" => match value("NAME|FILE|URL|none")? {
                "" => return Err("--distro needs a NAME, FILE, URL or none".into()),
                v => once(&mut distro, distro_of(v, |p| Path::new(p).exists()), a)?,
            },
            "--cpus" => {
                let v = value("N")?;
                match count::<u32>(v).filter(|n| (1..=32).contains(n)) {
                    Some(n) => once(&mut cpus, n, a)?,
                    // Node's text, with its literal N.
                    None => return Err("--cpus N: 1 to 32 CPUs".into()),
                }
            }
            "--smp" => {
                return Err("--smp is not a flag of js/cli.ts (it has --cpus N)".into());
            }
            "--cpu-engine" => {
                let e = match value("kwemu|auto|native")? {
                    "kwemu" => CpuEngine::Kwemu,
                    "auto" => CpuEngine::Auto,
                    "native" => CpuEngine::Native,
                    _ => return Err("--cpu-engine kwemu|auto|native".into()),
                };
                once(&mut cpu_engine, e, a)?;
            }
            "--lane-check" => lane_check = true,
            "--lane-rings" => {
                let m = match value("auto|off|on")? {
                    "auto" => RingMode::Auto,
                    "off" => RingMode::Off,
                    "on" => RingMode::On,
                    _ => return Err("--lane-rings auto|off|on".into()),
                };
                once(&mut lane_rings, m, a)?;
            }
            _ => return Err(format!("unknown flag {a} (see --help)")),
        }
    }
    let swap = match (zram, zswap) {
        (Some(_), Some(_)) => return Err("--zram and --zswap: choose one".into()),
        (Some(m), None) => Some(Swap::Zram(m)),
        (None, Some(m)) => Some(Swap::Zswap(m)),
        (None, None) => None,
    };
    // An empty --input is no --input, as in js/cli.ts.
    let input = input.filter(|i| !i.is_empty());
    if delay.is_some() && input.is_none() {
        return Err("--input-delay needs --input".into());
    }
    let cpu_engine = cpu_engine.unwrap_or_default();
    if lane_check && cpu_engine == CpuEngine::Kwemu {
        return Err("--lane-check needs --cpu-engine auto or native".into());
    }
    if lane_rings.is_some() && cpu_engine == CpuEngine::Kwemu {
        return Err("--lane-rings needs --cpu-engine auto or native".into());
    }
    if no_vsock && !forwards.is_empty() {
        return Err("--forward needs vsock (kwtty connects in the guest); drop --no-vsock".into());
    }
    if no_vsock && !mounts.is_empty() {
        return Err(
            "--mount needs vsock (the 9p server and kwtty run over it); drop --no-vsock".into(),
        );
    }
    if no_vsock && wasi {
        return Err("--wasi needs vsock (kwwasi connects over it); drop --no-vsock".into());
    }
    // --data-template without --data is ignored, as in js/cli.ts.
    let data = data.map(|file| DataArg { file, template });
    // Alpine, unless the boot is a custom one (js/cli.ts:327-330).
    let custom = initrd.is_some() || append.is_some() || !disks.is_empty();
    let distro_from_snapshot = restore.is_some() && distro.is_none();
    let distro_is_default = distro.is_none() && !custom && restore.is_none();
    let distro = distro.unwrap_or(if custom || restore.is_some() {
        Distro::None
    } else {
        Distro::Name("alpine".into())
    });
    // Disks without --distro or --initrd boot root=/dev/wda with no initramfs, also with
    // --append (js/cli.ts:331-333).
    let initrd = initrd.unwrap_or(if disks.is_empty() || distro != Distro::None {
        Initrd::Bundled
    } else {
        Initrd::None
    });
    let defaults = Options::default();
    let opts = Options {
        kernel,
        initrd,
        append,
        user,
        aslr,
        swap,
        mem_mib: mem.unwrap_or(defaults.mem_mib),
        jit,
        jit_budget: budget,
        jit_reset,
        stats,
        cpus: cpus.unwrap_or(defaults.cpus),
        cpu_engine,
        lane_check,
        lane_rings: lane_rings.unwrap_or_default(),
        distro,
        distro_is_default,
        disks,
        data,
        snapshot,
        cwd,
        // Node's network: direct (10.0.2.2 the host's loopback) or Wisp; --no-net wins over its
        // flags.
        net: (!no_net).then(|| {
            Net::cli(
                wisp.map_or(NetBackendKind::Direct, NetBackendKind::Wisp),
                mtu,
            )
        }),
        // Node's device, with the open limits.
        vsock: (!no_vsock).then(|| Vsock {
            forwards,
            wasi: wasi.then(WasiOptions::open),
            ..Vsock::cli().with_env(|k| std::env::var(k).ok())
        }),
        shm: shm.then(|| Shm::cli().with_env(|k| std::env::var(k).ok())),
        ..defaults
    };
    opts.check_disk_count()?;
    Ok(Cli {
        opts,
        timeout: timeout.filter(|&t| t > 0.0),
        input,
        input_delay: delay.unwrap_or(0.0),
        size,
        mounts,
        restore,
        distro_from_snapshot,
    })
}

/// A restore's default distro (js/cli.ts:330): the image the snapshot names, when its first disk
/// is a distro, else none.
pub(crate) fn restore_distro(s: &Snapshot, exists: impl Fn(&str) -> bool) -> Distro {
    match s.disks().first() {
        Some(d) if d.identity.starts_with("distro ") => distro_of(&d.name, exists),
        _ => Distro::None,
    }
}

/// `rel` of a path as typed: resolved against `cwd` first.
pub(crate) fn rel_typed(p: &Path, cwd: &Path) -> String {
    rel(&resolve(&p.to_string_lossy(), cwd), cwd)
}

/// js/cli.ts's snapshot line for a saved file: `FILE` as typed, sizes in MiB.
pub(crate) fn snapshot_line(
    file: &Path,
    bytes: u64,
    s: &Snapshot,
    copied: Duration,
    written: Duration,
) -> String {
    const MIB: f64 = 1_048_576.0;
    format!(
        "\n[host] snapshot: {}, {:.1} MiB of {} MiB ({:.0} MiB free left out, parked and copied in {:.0} ms, written in {:.0} ms)",
        file.display(),
        bytes as f64 / MIB,
        s.memory_bytes() as f64 / MIB,
        s.free_bytes() as f64 / MIB,
        copied.as_secs_f64() * 1e3,
        written.as_secs_f64() * 1e3,
    )
}

/// js/cli.ts's line for a restore: the CPUs only when there is more than one.
pub(crate) fn restoring_line(file: &str, s: &Snapshot) -> String {
    let cpus = if s.cpus() > 1 {
        format!(", {} CPUs", s.cpus())
    } else {
        String::new()
    };
    format!(
        "[host] restoring {file} ({} MiB{cpus})",
        s.memory_bytes() as f64 / 1_048_576.0
    )
}

/// The `{...}` token of js/cli.ts's `--input` split at the start of `b`: (its text, its length).
fn token_at(b: &[u8]) -> Option<(&[u8], usize)> {
    if b.first() != Some(&b'{') {
        return None;
    }
    // No token holds a "}", so a token ends at the first one.
    let end = 1 + b[1..].iter().position(|&c| c == b'}')?;
    let t = &b[1..end];
    let pause = !t.is_empty() && t.iter().all(|&c| c.is_ascii_digit() || c == b'.');
    let named = t == b"sync"
        || NOT_YET_TOKENS
            .iter()
            .chain(SNAPSHOT_TOKENS)
            .any(|n| t.len() > n.len() + 1 && t.starts_with(n.as_bytes()) && t[n.len()] == b'=');
    (pause || named).then_some((t, end + 1))
}

/// `\n` is a newline, `^C` byte 3, `{N}` a pause of N seconds, `{sync}` a sync, `{save=FILE}`
/// and `{suspend=FILE}` snapshots; js/cli.ts's other tokens are refused.
pub(crate) fn parse_input_script(s: &str) -> Result<Vec<Step>, String> {
    // In js/cli.ts's order: \n and ^C first, then the tokens.
    let s = s.replace("\\n", "\n").replace("^C", "\x03");
    let b = s.as_bytes();
    let (mut steps, mut text, mut i) = (Vec::new(), Vec::new(), 0);
    while i < b.len() {
        let Some((t, len)) = token_at(&b[i..]) else {
            text.push(b[i]);
            i += 1;
            continue;
        };
        if !text.is_empty() {
            steps.push(Step::Send(std::mem::take(&mut text)));
        }
        let t = String::from_utf8_lossy(t);
        if t == "sync" {
            steps.push(Step::Sync);
        } else if let Some(f) = t.strip_prefix("save=") {
            steps.push(Step::Save(PathBuf::from(f)));
        } else if let Some(f) = t.strip_prefix("suspend=") {
            steps.push(Step::Suspend(PathBuf::from(f)));
        } else if t.bytes().all(|c| c.is_ascii_digit() || c == b'.') {
            let s = seconds(&t)
                .ok_or_else(|| format!("--input: the pause {{{t}}} is not a number of seconds"))?;
            steps.push(Step::Wait(s));
        } else {
            let name = t.split('=').next().unwrap_or_default();
            return Err(not_yet(&format!("--input {{{name}=...}}")));
        }
        i += len;
    }
    if !text.is_empty() {
        steps.push(Step::Send(text));
    }
    Ok(steps)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::net::SocketAddr;
    use wasmkernel::{
        ChannelLimits, CpuEngine, DataArg, DiskArg, Distro, ForwardSpec, Initrd, Net,
        NetBackendKind, RingMode, Shm, WasiOptions,
    };

    fn p(a: &[&str]) -> Parsed {
        parse_args(&a.iter().map(|s| s.to_string()).collect::<Vec<_>>())
    }

    fn refused(a: &[&str]) -> String {
        match p(a) {
            Parsed::Refused(m) => m,
            _ => panic!("{a:?} was not refused"),
        }
    }

    #[test]
    fn swap_flags_parse_as_js_cli() {
        let swap = |a: &[&str]| match p(a) {
            Parsed::Run(c) => c.opts.swap,
            _ => panic!("{a:?}"),
        };
        assert_eq!(swap(&["k"]), None);
        assert_eq!(swap(&["k", "--zram"]), Some(Swap::Zram(None)));
        assert_eq!(swap(&["k", "--zram=64"]), Some(Swap::Zram(Some(64))));
        assert_eq!(swap(&["k", "--zram=1.9"]), Some(Swap::Zram(Some(1))));
        assert_eq!(swap(&["k", "--zswap=16"]), Some(Swap::Zswap(Some(16))));
        assert_eq!(swap(&["k", "--zswap"]), Some(Swap::Zswap(None)));
        for v in ["0", "", "x", "-3", "inf", "0.5"] {
            let a = format!("--zram={v}");
            assert_eq!(refused(&["k", &a]), format!("{a}: --zram or --zram=MiB"));
        }
        assert_eq!(
            refused(&["k", "--zswap=0"]),
            "--zswap=0: --zswap or --zswap=MiB"
        );
        assert_eq!(
            refused(&["k", "--zram", "--zswap"]),
            "--zram and --zswap: choose one"
        );
        assert_eq!(
            refused(&["k", "--zram", "--zram=8"]),
            "--zram is given twice"
        );
        assert!(swap(&["k", "--restore", "a", "--zram"]).is_some());
    }

    #[test]
    fn aslr_is_a_flag() {
        let Parsed::Run(c) = p(&["k", "--aslr"]) else {
            panic!()
        };
        assert!(c.opts.aslr);
        let Parsed::Run(c) = p(&["k"]) else { panic!() };
        assert!(!c.opts.aslr);
        assert_eq!(
            refused(&["k", "--aslr=1"]),
            "unknown flag --aslr=1 (see --help)"
        );
    }

    #[test]
    fn no_jit_reset_turns_the_jit_reset_off() {
        let Parsed::Run(c) = p(&["k.wasm"]) else {
            panic!()
        };
        assert!(c.opts.jit_reset, "on by default");
        let Parsed::Run(c) = p(&["k.wasm", "--no-jit-reset", "--jit-budget", "64"]) else {
            panic!("--no-jit-reset is a flag")
        };
        assert_eq!((c.opts.jit_reset, c.opts.jit_budget), (false, Some(64)));
        assert!(USAGE.contains("[--no-jit-reset]"), "{USAGE}");
        assert!(USAGE.contains("--no-jit-reset leaves"), "{USAGE}");
    }

    #[test]
    fn accepts_the_supported_flags() {
        let Parsed::Run(c) = p(&[
            "--kernel",
            "k.wasm",
            "--initrd",
            "base-test",
            "--append",
            "console=hvc0 rdinit=/usr/bin/kwtest",
            "--mem",
            "1024",
            "--timeout",
            "600",
            "--no-jit",
            "--stats",
            "--size",
            "100x30",
            "--user",
            "root",
            "--jit-budget",
            "4096",
        ]) else {
            panic!()
        };
        assert_eq!(c.opts.kernel, Some(std::path::PathBuf::from("k.wasm")));
        assert!(
            matches!(&c.opts.initrd, Initrd::File(f) if f == std::path::Path::new("vendor/build/initramfs/base-test.cpio"))
        );
        assert_eq!(
            (
                c.opts.mem_mib,
                c.opts.jit,
                c.opts.stats,
                c.timeout,
                c.size,
                c.opts.jit_budget
            ),
            (1024, false, true, Some(600.0), Some((100, 30)), Some(4096))
        );
        assert_eq!(
            c.opts.append.as_deref(),
            Some("console=hvc0 rdinit=/usr/bin/kwtest")
        );
        assert_eq!(c.opts.user.as_deref(), Some("root"));
    }

    #[test]
    fn kernel_can_be_positional_and_defaults_hold() {
        let Parsed::Run(c) = p(&["k.wasm"]) else {
            panic!()
        };
        assert_eq!((c.opts.mem_mib, c.opts.jit), (512, true));
        assert!(matches!(c.opts.initrd, Initrd::Bundled));
        assert_eq!(c.opts.kernel, Some(std::path::PathBuf::from("k.wasm")));
        assert_eq!(
            (c.timeout, c.input.as_deref(), c.input_delay, c.size),
            (None, None, 0.0, None)
        );
        assert_eq!(
            (
                c.opts.append.as_deref(),
                c.opts.user.as_deref(),
                c.opts.stats,
                c.opts.jit_budget
            ),
            (None, None, false, None)
        );
        // No kernel: the default one, from the checkout or the release.
        let Parsed::Run(c) = p(&[]) else { panic!() };
        assert_eq!(c.opts.kernel, None);
        let Parsed::Run(c) = p(&["--distro", "none"]) else {
            panic!()
        };
        assert_eq!((c.opts.kernel, c.opts.distro), (None, Distro::None));
    }

    #[test]
    fn initrd_forms() {
        let initrd = |v: &str| match p(&["k", "--initrd", v]) {
            Parsed::Run(c) => c.opts.initrd,
            _ => panic!("{v} was refused"),
        };
        assert_eq!(initrd("none"), Initrd::None);
        assert_eq!(initrd("x.cpio"), Initrd::File("x.cpio".into()));
        assert_eq!(
            initrd("dir/x.cpio.gz"),
            Initrd::File("dir/x.cpio.gz".into())
        );
        assert_eq!(
            initrd("base"),
            Initrd::File("vendor/build/initramfs/base.cpio".into())
        );
    }

    #[test]
    fn disk_flags() {
        let run = |a: &[&str]| match p(a) {
            Parsed::Run(c) => c.opts,
            _ => panic!("{a:?} was refused"),
        };
        let disk = |path: &str, read_only| DiskArg {
            path: path.into(),
            read_only,
        };
        let o = run(&["k", "--disk", "a.img", "--disk", "b.img:ro"]);
        assert_eq!(o.disks, [disk("a.img", false), disk("b.img", true)]);
        // A file whose whole name ends in ":ro" is that file, writable.
        assert_eq!(disk_of("c:ro", |p| p == "c:ro"), disk("c:ro", false));
        assert_eq!(disk_of("c:ro", |_| false), disk("c", true));
        assert_eq!(
            run(&["k", "--disk", "http://h/x:ro"]).disks,
            [disk("http://h/x", true)]
        );
        // Disks without --initrd boot without an initramfs, also with --append.
        assert_eq!(o.initrd, Initrd::None);
        assert_eq!(
            run(&["k", "--disk", "a.img", "--append", "x=1"]).initrd,
            Initrd::None
        );
        assert_eq!(
            run(&["k", "--disk", "a.img", "--initrd", "base"]).initrd,
            Initrd::File("vendor/build/initramfs/base.cpio".into())
        );
        assert!(run(&["k"]).disks.is_empty());
        let mut a = vec!["k"];
        for _ in 0..16 {
            a.extend(["--disk", "a.img"]);
        }
        assert_eq!(run(&a).disks.len(), 16);
        a.extend(["--disk", "a.img"]);
        let m = refused(&a);
        assert!(m.contains("--disk") && m.contains("16"), "{m}");
        assert!(refused(&["k", "--disk"]).contains("--disk"));
    }

    #[test]
    fn snapshot_flag() {
        let run = |a: &[&str]| match p(a) {
            Parsed::Run(c) => c.opts,
            _ => panic!("{a:?} was refused"),
        };
        assert!(!run(&["k"]).snapshot);
        assert!(run(&["k", "--snapshot"]).snapshot);
        assert!(run(&["k", "--disk", "a.img", "--snapshot"]).snapshot);
    }

    #[test]
    fn data_flags() {
        let run = |a: &[&str]| match p(a) {
            Parsed::Run(c) => c.opts,
            _ => panic!("{a:?} was refused"),
        };
        let o = run(&["k", "--data", "d.img", "--data-template", "t.gz"]);
        let want = DataArg {
            file: "d.img".into(),
            template: Some("t.gz".into()),
        };
        assert_eq!(o.data, Some(want));
        // ":ro" stays: the machine applies --disk's rule after the existence check.
        let o = run(&["k", "--data-template", "t.gz", "--data", "d.img:ro"]);
        assert_eq!(o.data.unwrap().file, std::path::PathBuf::from("d.img:ro"));
        // --data-template without --data is ignored, as in js/cli.ts.
        assert_eq!(run(&["k", "--data-template", "t.gz"]).data, None);
        assert_eq!(run(&["k"]).data, None);
        // The data disk does not make a disk boot.
        assert_eq!(run(&["k", "--data", "d.img"]).initrd, Initrd::Bundled);
        assert!(refused(&["k", "--data", "a", "--data", "b"]).contains("twice"));
        assert!(refused(&["k", "--data"]).contains("--data"));
        let mut a = vec!["k", "--data", "d.img"];
        for _ in 0..16 {
            a.extend(["--disk", "a.img"]);
        }
        let m = refused(&a);
        assert!(m.contains("17") && m.contains("16"), "{m}");
        a.truncate(a.len() - 2);
        assert!(matches!(p(&a), Parsed::Run(_)));
    }

    #[test]
    fn distro_forms_and_the_default() {
        let run = |a: &[&str]| match p(a) {
            Parsed::Run(c) => c.opts,
            _ => panic!("{a:?} was refused"),
        };
        let distro = |a: &[&str]| run(a).distro;
        let name = |n: &str| Distro::Name(n.into());
        assert_eq!(distro(&["k"]), name("alpine"));
        // The messages say whether the NAME was the default (js/cli.ts:427).
        assert!(run(&["k"]).distro_is_default);
        assert!(!run(&["k", "--distro", "alpine"]).distro_is_default);
        assert!(!run(&["k", "--distro", "none"]).distro_is_default);
        assert_eq!(run(&["k"]).initrd, Initrd::Bundled);
        // A custom boot has no default distro (js/cli.ts:327-330); --data is not one.
        for a in [
            &["k", "--initrd", "none"][..],
            &["k", "--append", "x"],
            &["k", "--disk", "a"],
        ] {
            assert_eq!(distro(a), Distro::None, "{a:?}");
        }
        assert_eq!(distro(&["k", "--data", "d.img"]), name("alpine"));
        assert_eq!(distro(&["k", "--distro", "none"]), Distro::None);
        assert_eq!(distro(&["k", "--distro", "debian"]), name("debian"));
        assert_eq!(
            distro(&["k", "--distro", "http://h/d.erofs"]),
            Distro::Url("http://h/d.erofs".into())
        );
        assert_eq!(
            distro(&["k", "--distro", "https://h/d.erofs"]),
            Distro::Url("https://h/d.erofs".into())
        );
        assert_eq!(
            distro(&["k", "--distro", "./d.erofs"]),
            Distro::file("./d.erofs")
        );
        assert_eq!(distro_of("alpine", |_| true), Distro::file("alpine"));
        assert_eq!(distro_of("alpine", |_| false), name("alpine"));
        // With a distro, --disk keeps the bundle's initramfs (js/cli.ts:331-333).
        let o = run(&["k", "--distro", "alpine", "--disk", "a"]);
        assert_eq!((o.distro, o.initrd), (name("alpine"), Initrd::Bundled));
        assert!(refused(&["k", "--distro", "a", "--distro", "b"]).contains("twice"));
        assert!(refused(&["k", "--distro"]).contains("--distro"));
    }

    #[test]
    fn the_disk_limit_counts_the_distro_and_the_data_disk() {
        let mut a = vec!["k", "--distro", "alpine", "--data", "d"];
        for _ in 0..15 {
            a.extend(["--disk", "a.img"]);
        }
        let m = refused(&a);
        assert!(m.contains("17") && m.contains("16"), "{m}");
        a.truncate(a.len() - 2);
        assert!(matches!(p(&a), Parsed::Run(_)));
    }

    #[test]
    fn flags_that_state_what_the_host_does_anyway_are_accepted() {
        for a in [
            &["k", "--distro", "none"][..],
            &["k", "--no-net"],
            &["k", "--cpus", "1"],
        ] {
            assert!(matches!(p(a), Parsed::Run(_)), "{a:?}");
        }
    }

    #[test]
    fn cpus_takes_1_to_32() {
        let cpus = |a: &[&str]| match p(a) {
            Parsed::Run(c) => c.opts.cpus,
            _ => panic!("{a:?}"),
        };
        // Not given: 1 at a boot, the snapshot's at a restore.
        assert_eq!(cpus(&["k"]), 0);
        for n in [1, 2, 16, 32] {
            assert_eq!(cpus(&["k", "--cpus", &n.to_string()]), n);
        }
        for bad in ["0", "33", "x", "-1", "", "2.5"] {
            assert_eq!(refused(&["k", "--cpus", bad]), "--cpus N: 1 to 32 CPUs");
        }
        assert!(refused(&["k", "--cpus"]).contains("--cpus"));
        assert!(refused(&["k", "--cpus", "2", "--cpus", "3"]).contains("--cpus"));
    }

    #[test]
    fn cpu_engine_flag_parses() {
        let engine = |a: &[&str]| match p(a) {
            Parsed::Run(c) => (c.opts.cpu_engine, c.opts.lane_check),
            _ => panic!("{a:?} was refused"),
        };
        assert_eq!(engine(&["k"]), (CpuEngine::Kwemu, false));
        assert_eq!(
            engine(&["k", "--cpu-engine", "kwemu"]),
            (CpuEngine::Kwemu, false)
        );
        assert_eq!(
            engine(&["k", "--cpu-engine", "auto"]),
            (CpuEngine::Auto, false)
        );
        assert_eq!(
            engine(&["k", "--cpu-engine", "native", "--lane-check"]),
            (CpuEngine::Native, true)
        );
        assert_eq!(
            engine(&["k", "--lane-check", "--cpu-engine", "auto"]),
            (CpuEngine::Auto, true)
        );
        for bad in ["x", "", "Native", "kvm", "hvf"] {
            assert_eq!(
                refused(&["k", "--cpu-engine", bad]),
                "--cpu-engine kwemu|auto|native"
            );
        }
        assert!(refused(&["k", "--cpu-engine"]).contains("--cpu-engine"));
        assert_eq!(
            refused(&["k", "--cpu-engine", "auto", "--cpu-engine", "native"]),
            "--cpu-engine is given twice"
        );
        // Check mode with kwemu would be ignored: refused, as --input-delay without --input.
        for a in [
            &["k", "--lane-check"][..],
            &["k", "--cpu-engine", "kwemu", "--lane-check"],
        ] {
            assert_eq!(refused(a), "--lane-check needs --cpu-engine auto or native");
        }
        assert_eq!(
            refused(&["k", "--cpu-engine=auto"]),
            "unknown flag --cpu-engine=auto (see --help)"
        );
    }

    #[test]
    fn lane_rings_flag_parses() {
        let rings = |a: &[&str]| match p(a) {
            Parsed::Run(c) => c.opts.lane_rings,
            _ => panic!("{a:?} was refused"),
        };
        assert_eq!(rings(&["k", "--cpu-engine", "native"]), RingMode::Auto);
        for (v, m) in [
            ("auto", RingMode::Auto),
            ("off", RingMode::Off),
            ("on", RingMode::On),
        ] {
            assert_eq!(rings(&["k", "--cpu-engine", "auto", "--lane-rings", v]), m);
            assert_eq!(
                rings(&["k", "--lane-rings", v, "--cpu-engine", "native"]),
                m
            );
        }
        for bad in ["x", "", "On", "yes"] {
            assert_eq!(
                refused(&["k", "--cpu-engine", "native", "--lane-rings", bad]),
                "--lane-rings auto|off|on"
            );
        }
        assert_eq!(
            refused(&[
                "k",
                "--cpu-engine",
                "native",
                "--lane-rings",
                "on",
                "--lane-rings",
                "off"
            ]),
            "--lane-rings is given twice"
        );
        // Rings with kwemu would be ignored: refused, as --lane-check.
        for a in [
            &["k", "--lane-rings", "on"][..],
            &["k", "--cpu-engine", "kwemu", "--lane-rings", "off"],
        ] {
            assert_eq!(refused(a), "--lane-rings needs --cpu-engine auto or native");
        }
    }

    #[test]
    fn smp_is_refused_with_its_new_text() {
        assert_eq!(
            refused(&["k", "--smp", "2"]),
            "--smp is not a flag of js/cli.ts (it has --cpus N)"
        );
    }

    #[test]
    fn no_vsock_turns_the_device_off() {
        let vsock = |a: &[&str]| match p(a) {
            Parsed::Run(c) => c.opts.vsock,
            _ => panic!("{a:?} was refused"),
        };
        let on = vsock(&["k"]).expect("the device is on by default");
        assert_eq!((on.limits, on.forwards), (ChannelLimits::open(), vec![]));
        assert_eq!(vsock(&["k", "--no-vsock"]), None);
    }

    #[test]
    fn net_flags() {
        let net = |a: &[&str]| match p(a) {
            Parsed::Run(c) => c.opts.net,
            _ => panic!("{a:?} was refused"),
        };
        let direct = |mtu| Some(Net::cli(NetBackendKind::Direct, mtu));
        assert_eq!(net(&[]), direct(None));
        assert_eq!(net(&["k", "--no-net"]), None);
        assert_eq!(net(&["k", "--net-mtu", "1400"]), direct(Some(1400)));
        assert_eq!(net(&["k", "--net-mtu", "65535"]), direct(Some(65535)));
        for v in ["0", "65536", "x", "-1", "", "1e3"] {
            let m = refused(&["k", "--net-mtu", v]);
            let want = format!("--net-mtu N: a whole number from 1 to 65535, not {v:?}");
            assert_eq!(m, want);
        }
        let twice = refused(&["k", "--net-mtu", "1400", "--net-mtu", "1400"]);
        assert!(
            twice.contains("--net-mtu") && twice.contains("twice"),
            "{twice}"
        );
        assert!(refused(&["k", "--net-mtu"]).contains("--net-mtu"));
        // --no-net wins, as in js/cli.ts; the values are still checked.
        assert_eq!(net(&["k", "--no-net", "--net-mtu", "1400"]), None);
        assert_eq!(net(&["k", "--net-mtu", "1400", "--no-net"]), None);
        assert!(refused(&["k", "--no-net", "--net-mtu", "0"]).contains("--net-mtu"));
        // Wisp: 10.0.2.2 is not the host's loopback.
        let wisp = |u: &str, mtu| Some(Net::cli(NetBackendKind::Wisp(u.into()), mtu));
        let w = net(&["k", "--net-wisp", "ws://h/"]);
        assert_eq!(w, wisp("ws://h/", None));
        assert!(!w.unwrap().policy.host_loopback);
        let w = net(&["k", "--net-mtu", "1400", "--net-wisp", "wss://h:8443/w"]);
        assert_eq!(w, wisp("wss://h:8443/w", Some(1400)));
        // As Node's WebSocket: http:// is ws://, https:// is wss://, in any case.
        for v in ["http://h", "https://h:8443/w", "WS://h/", "ws://h:/"] {
            assert_eq!(net(&["k", "--net-wisp", v]), wisp(v, None), "{v}");
        }
        let bad = [
            "ftp://h",
            "h",
            "",
            "wsx://h",
            "ws://",
            "ws://:80/",
            "ws://h:99999/",
            "ws://h:x/",
        ];
        for v in bad {
            let m = refused(&["k", "--net-wisp", v]);
            let want = format!(
                "--net-wisp URL: a ws:// or wss:// URL (or http://, https://) with a host and a \
                 port up to 65535, not {v:?}"
            );
            assert_eq!(m, want);
        }
        let twice = refused(&["k", "--net-wisp", "ws://a/", "--net-wisp", "ws://b/"]);
        assert!(
            twice.contains("--net-wisp") && twice.contains("twice"),
            "{twice}"
        );
        assert!(refused(&["k", "--net-wisp"]).contains("--net-wisp"));
        assert_eq!(net(&["k", "--no-net", "--net-wisp", "ws://h/"]), None);
        assert!(refused(&["k", "--no-net", "--net-wisp", "ftp://h"]).contains("--net-wisp"));
        for f in [
            "--tailscale",
            "--tailscale-authkey",
            "--tailscale-state",
            "--tailscale-login-server",
            "--tailscale-hostname",
            "--tailscale-accept-routes",
            "--tailscale-rewrite",
            "--tailscale-exit-node",
        ] {
            let m = refused(&["k", f, "x"]);
            assert!(m.starts_with(&format!("{f}: ")), "{m}");
        }
    }

    #[test]
    fn mount_flags() {
        let cwd = std::env::current_dir().unwrap();
        let mounts = |a: &[&str]| match p(a) {
            Parsed::Run(c) => c.mounts,
            Parsed::Refused(m) => panic!("{a:?} was refused: {m}"),
            _ => panic!("{a:?}"),
        };
        let arg = |d: &str, path: &str, read_only| MountArg {
            dir: cwd.join(d),
            path: path.into(),
            read_only,
        };
        assert_eq!(mounts(&["k", "--mount", "d:/t"]), [arg("d", "/t", false)]);
        assert_eq!(mounts(&["k", "--mount", "d:/t:ro"]), [arg("d", "/t", true)]);
        assert_eq!(
            mounts(&["k", "--mount", "d:/t:rw"]),
            [arg("d", "/t", false)]
        );
        assert_eq!(
            mounts(&["k", "--mount", "a:b:/t"]),
            [arg("a:b", "/t", false)]
        );
        assert_eq!(
            mounts(&["k", "--mount", "d:/t//x/"]),
            [arg("d", "/t/x", false)]
        );
        assert_eq!(
            mounts(&["k", "--mount", "d/./e/..:/t", "--mount", "e:/u"]),
            [arg("d", "/t", false), arg("e", "/u", false)]
        );
        let bad = |v: &str| format!("--mount HOSTDIR:GUESTPATH[:ro], not {v:?}");
        for v in ["d", "d:t", ":/t", "d:/t:rx", ""] {
            assert_eq!(refused(&["k", "--mount", v]), bad(v));
        }
        assert_eq!(
            refused(&["k", "--mount", "d:/a/../b"]),
            "--mount: mount path \"/a/../b\": no \"..\" parts"
        );
        assert_eq!(
            refused(&["k", "--mount", "d:/t", "--mount", "e:/t/"]),
            "--mount: the guest path /t is given twice"
        );
        let no_vsock = "--mount needs vsock (the 9p server and kwtty run over it); drop --no-vsock";
        assert_eq!(refused(&["k", "--no-vsock", "--mount", "d:/t"]), no_vsock);
        assert_eq!(refused(&["k", "--mount", "d:/t", "--no-vsock"]), no_vsock);
    }

    #[test]
    fn open_mounts_checks_the_folders() {
        let dir = std::env::temp_dir().join(format!("unk-mounts-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("sub")).unwrap();
        std::fs::write(dir.join("f"), b"x").unwrap();
        let arg = |d: PathBuf| MountArg {
            dir: d,
            path: "/t".into(),
            read_only: true,
        };
        let specs = open_mounts(&[arg(dir.join("sub"))], &dir).unwrap();
        assert_eq!(specs.len(), 1);
        assert_eq!(specs[0].path, "/t");
        assert!(specs[0].opts.read_only);
        // Under the current directory the folder is named relative to it; elsewhere as
        // path.relative does.
        let err = |d: PathBuf, cwd: &Path| open_mounts(&[arg(d)], cwd).unwrap_err();
        assert_eq!(err(dir.join("f"), &dir), "--mount: f is not a directory");
        assert_eq!(
            err(dir.join("no/such"), &dir),
            "--mount: no/such is not a directory"
        );
        assert_eq!(
            err(dir.join("no"), &dir.join("sub")),
            "--mount: ../no is not a directory"
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn forward_flags() {
        let forwards = |a: &[&str]| match p(a) {
            Parsed::Run(c) => c.opts.vsock.expect("the device").forwards,
            _ => panic!("{a:?} was refused"),
        };
        let spec = |host: u16, guest_port| ForwardSpec {
            host: SocketAddr::from(([127, 0, 0, 1], host)),
            guest_port,
        };
        assert_eq!(forwards(&["k", "--forward", "8080:80"]), [spec(8080, 80)]);
        let two = forwards(&["k", "--forward", "8080:80", "--forward", "1:65535"]);
        assert_eq!(two, [spec(8080, 80), spec(1, 65535)]);
        for v in ["0:80", "80:0", "80", "a:b", "65536:1", "1:2:3", "", " 1:2"] {
            let want = format!("--forward HOSTPORT:GUESTPORT (ports 1 to 65535), not {v:?}");
            assert_eq!(refused(&["k", "--forward", v]), want);
        }
        let needs = "--forward needs vsock (kwtty connects in the guest); drop --no-vsock";
        assert_eq!(refused(&["k", "--no-vsock", "--forward", "1:2"]), needs);
        assert_eq!(refused(&["k", "--forward", "1:2", "--no-vsock"]), needs);
    }

    #[test]
    fn shm_turns_the_device_on() {
        let shm = |a: &[&str]| match p(a) {
            Parsed::Run(c) => c.opts.shm,
            _ => panic!("{a:?} was refused"),
        };
        assert_eq!(shm(&["k", "--shm"]), Some(Shm::cli()));
        assert_eq!(shm(&["k"]), None);
    }

    #[test]
    fn wasi_serves_programs_with_the_open_limits() {
        let wasi = |a: &[&str]| match p(a) {
            Parsed::Run(c) => c.opts.vsock.and_then(|v| v.wasi),
            _ => panic!("{a:?} was refused"),
        };
        assert_eq!(wasi(&["k", "--wasi"]), Some(WasiOptions::open()));
        assert_eq!(wasi(&["k"]), None);
    }

    #[test]
    fn wasi_with_no_vsock_is_refused() {
        let want = "--wasi needs vsock (kwwasi connects over it); drop --no-vsock";
        assert_eq!(refused(&["k", "--no-vsock", "--wasi"]), want);
        assert_eq!(refused(&["k", "--wasi", "--no-vsock"]), want);
    }

    const LACKED: [&str; 23] = [
        "bluetooth",
        "camera",
        "display",
        "gpu",
        "profile",
        "profile-hz",
        "profile-insns",
        "profile-root",
        "serial",
        "sound",
        "sound-in",
        "sound-in-wav",
        "sound-wav",
        "tailscale",
        "tailscale-accept-routes",
        "tailscale-authkey",
        "tailscale-exit-node",
        "tailscale-hostname",
        "tailscale-login-server",
        "tailscale-rewrite",
        "tailscale-state",
        "usb",
        "worker",
    ];

    #[test]
    fn every_node_flag_this_host_lacks_is_refused_by_name() {
        assert_eq!(NOT_YET, LACKED);
        for n in LACKED {
            assert_eq!(
                refused(&["k", &format!("--{n}")]),
                format!("--{n}: this host does not have it yet")
            );
        }
        for (a, n) in [
            (&["k", "--camera=h264"][..], "camera"),
            (&["k", "--display=1280x720@96"], "display"),
            (&["k", "--worker=messages"], "worker"),
            (&["k", "--sound-in-wav", "f.wav"], "sound-in-wav"),
        ] {
            assert_eq!(refused(a), format!("--{n}: this host does not have it yet"));
        }
    }

    #[test]
    fn every_node_token_this_host_lacks_is_refused_by_name() {
        for (t, n) in [
            ("{fb=a.ppm}", "fb"),
            ("{key=KeyA:1}", "key"),
            ("{rel=1,2}", "rel"),
            ("{btn=left:1}", "btn"),
            ("{wheel=-1}", "wheel"),
            ("{abs=50%,50%}", "abs"),
            ("{abtn=left:0}", "abtn"),
            ("{awheel=2}", "awheel"),
        ] {
            assert_eq!(
                parse_input_script(t).unwrap_err(),
                format!("--input {{{n}=...}}: this host does not have it yet")
            );
        }
    }

    /// Every flag of js/cli.ts: parsed here or refused by name, never "unknown flag".
    const NODE_FLAGS: &[&str] = &[
        "kernel",
        "distro",
        "initrd",
        "append",
        "user",
        "aslr",
        "mem",
        "zram",
        "zswap",
        "timeout",
        "input",
        "input-delay",
        "size",
        "stats",
        "profile",
        "profile-hz",
        "profile-insns",
        "profile-root",
        "disk",
        "snapshot",
        "data",
        "data-template",
        "no-net",
        "net-wisp",
        "net-mtu",
        "no-jit",
        "display",
        "gpu",
        "tailscale",
        "tailscale-authkey",
        "tailscale-state",
        "tailscale-login-server",
        "tailscale-hostname",
        "tailscale-accept-routes",
        "tailscale-rewrite",
        "tailscale-exit-node",
        "sound",
        "sound-wav",
        "sound-in",
        "sound-in-wav",
        "camera",
        "no-vsock",
        "shm",
        "serial",
        "bluetooth",
        "usb",
        "worker",
        "cpus",
        "mount",
        "forward",
        "wasi",
        "restore",
        "help",
    ];

    /// The flag names js/cli.ts reads: `opt("x")`, `flag("x")`, `"--x"` literals, and the
    /// names in js/node/tailscale-args.ts.
    fn flags_in(text: &str, out: &mut std::collections::BTreeSet<String>) {
        let b = text.as_bytes();
        let name_at = |i: usize| {
            let n: String = text[i..]
                .chars()
                .take_while(|c| c.is_ascii_lowercase() || *c == '-')
                .collect();
            (!n.is_empty() && !n.ends_with('-')).then_some(n)
        };
        for (i, _) in text.char_indices() {
            for pre in ["opt(\"", "flag(\"", "sizeFlag(\"", "\"--"] {
                if b[i..].starts_with(pre.as_bytes()) {
                    out.extend(name_at(i + pre.len()));
                }
            }
        }
    }

    #[test]
    fn every_flag_of_js_cli_is_parsed_or_refused_by_name() {
        let root = std::env::var_os("UNKERNEL_DIR")
            .expect("set UNKERNEL_DIR to an unkernel checkout (this test reads its js/cli.ts)");
        let cli = std::path::Path::new(&root).join("js/cli.ts");
        let text = std::fs::read_to_string(&cli)
            .unwrap_or_else(|e| panic!("UNKERNEL_DIR: {}: {e}", cli.display()));
        let mut found = std::collections::BTreeSet::new();
        flags_in(&text, &mut found);
        let ts =
            std::fs::read_to_string(std::path::Path::new(&root).join("js/node/tailscale-args.ts"))
                .expect("UNKERNEL_DIR: js/node/tailscale-args.ts");
        let list = ts
            .split("TAILSCALE_FLAGS = [")
            .nth(1)
            .and_then(|l| l.split(']').next());
        for n in list.expect("TAILSCALE_FLAGS").split(',') {
            found.insert(n.trim().trim_matches('"').to_string());
        }
        let want: std::collections::BTreeSet<String> =
            NODE_FLAGS.iter().map(|s| s.to_string()).collect();
        assert_eq!(found, want, "js/cli.ts and NODE_FLAGS differ");
        // The bare tokens (`{N}`, `{sync}`) and the `{token=...}` names of the --input split regex.
        let (bare, re) = text
            .split("split(/\\{(")
            .nth(1)
            .and_then(|r| r.split(")=[^}]+)\\}/)").next())
            .and_then(|r| r.split_once("(?:"))
            .expect("the --input split regex in js/cli.ts");
        assert_eq!(
            bare, r"[\d.]+|sync|",
            "js/cli.ts has new bare --input tokens"
        );
        for t in re.split('|') {
            assert!(
                NOT_YET_TOKENS.contains(&t) || SNAPSHOT_TOKENS.contains(&t),
                "js/cli.ts has the --input token {{{t}=...}} that this host neither runs nor refuses"
            );
        }
        for n in NODE_FLAGS {
            if let Parsed::Refused(m) = p(&["k", &format!("--{n}"), "v"]) {
                assert!(!m.starts_with("unknown flag"), "--{n}: {m}");
            }
        }
    }

    #[test]
    fn everything_else_is_refused_by_name() {
        for (a, word) in [
            (&["k", "--smp", "2"][..], "--smp"),
            (&["k", "--display"], "--display"),
            (&["k", "--sound"], "--sound"),
            (&["k", "--worker"], "--worker"),
            (&["k", "--profile", "f"], "--profile"),
            (&["k", "--frobnicate"], "--frobnicate"),
            (&["k", "--mem"], "--mem"),
            (&["k", "--mem", "x"], "--mem"),
            (&["k", "--size", "80"], "--size"),
        ] {
            let m = refused(a);
            assert!(m.contains(word), "{m}");
        }
    }

    #[test]
    fn values_and_forms_that_would_be_ignored_are_refused() {
        for (a, word) in [
            (&["k", "--display=1280x720"][..], "--display"),
            (&["k", "--worker=shared"], "--worker"),
            (&["k", "--mem", "64", "--mem", "128"], "--mem"),
            (&["k", "--kernel", "j"], "kernel"),
            (&["k", "--no-jit", "j"], "\"j\""),
            (&["k", "--user", ""], "--user"),
            (&["k", "--data", ""], "--data"),
            (&["k", "--distro", ""], "--distro"),
            (&["k", "--timeout", "-1"], "--timeout"),
            (&["k", "--timeout", "inf"], "--timeout"),
            (&["k", "--input-delay", "x"], "--input-delay"),
            (&["k", "--size", "0x24"], "--size"),
            (&["k", "--size", "80x70000"], "--size"),
            (&["k", "--jit-budget", "-1"], "--jit-budget"),
            (&["k", "-x"], "-x"),
        ] {
            let m = refused(a);
            assert!(m.contains(word), "{a:?}: {m}");
        }
        // A zero timeout is no timeout, as in js/cli.ts.
        let Parsed::Run(c) = p(&["k", "--timeout", "0"]) else {
            panic!()
        };
        assert_eq!(c.timeout, None);
    }

    #[test]
    fn an_empty_input_is_no_input() {
        // js/cli.ts tests the text as a boolean: "" leaves stdin as the console, raw on a terminal.
        let Parsed::Run(c) = p(&["k", "--input", ""]) else {
            panic!()
        };
        assert_eq!(c.input, None);
        let m = refused(&["k", "--input", "", "--input-delay", "1"]);
        assert!(m.contains("--input-delay needs --input"), "{m}");
        assert!(refused(&["k", "--input", "", "--input", "x"]).contains("twice"));
    }

    #[test]
    fn help() {
        assert!(matches!(p(&["--help"]), Parsed::Help));
        assert!(matches!(p(&["k", "-h"]), Parsed::Help));
        assert!(USAGE.starts_with("Usage: wasmkernel "));
        // The network's flags, as js/cli.ts lists them; --no-net is not among the no-ops.
        assert!(USAGE.contains("[--no-net | --net-wisp URL] [--net-mtu N]"));
        assert_eq!(USAGE.matches("[--no-vsock]").count(), 1);
        assert!(!USAGE.contains("--no-vsock and --cpus 1 are accepted"));
        assert!(USAGE.contains("--cpus N runs the SMP kernel on N CPUs (1 to 32"));
        assert!(!USAGE.contains("--cpus 1 is accepted"));
        assert!(!USAGE.contains("--no-net, --no-vsock"));
        // The guest channel: its flags, its stats line and the clock hook's variable.
        for s in [
            "[--forward HOSTPORT:GUESTPORT]...",
            "--forward HOSTPORT:GUESTPORT listens",
            "--no-vsock leaves it out",
            "[--mount HOSTDIR:GUESTPATH[:ro]]...",
            "--mount HOSTDIR:GUESTPATH[:ro] (repeatable)",
            "[host] vsock:",
            "UNKERNEL_VSOCK_CLOCK_HOOK",
        ] {
            assert!(USAGE.contains(s), "{s}");
        }
        let flat = USAGE.split_whitespace().collect::<Vec<_>>().join(" ");
        for s in [
            "kw9p mounts it once kwtty answers",
            ":ro makes it read-only",
            "host changes show in the guest within 1 s",
            "uid and gid 1000's",
            "never followed on the host",
        ] {
            assert!(flat.contains(s), "{s}");
        }
        let lacks = USAGE.split("These flags and tokens of js/cli.ts").nth(1);
        let lacks = lacks.expect("the paragraph of the flags it lacks");
        assert!(
            !lacks.contains("forward") && !lacks.contains("mount"),
            "{lacks}"
        );
        for s in ["--shm", "--wasi", "WASI programs", "shared memory"] {
            assert!(USAGE.contains(s), "{s}");
        }
        for s in ["--shm", "--wasi", "WASI programs", "shared memory"] {
            assert!(!lacks.contains(s), "{s}: {lacks}");
        }
        // The native lane's flags: in the flag list at the top and explained below it.
        let synopsis = USAGE.split("\n\n").next().unwrap_or_default();
        for s in [
            "[--cpu-engine kwemu|auto|native]",
            "[--lane-check]",
            "[--lane-rings auto|off|on]",
        ] {
            assert!(synopsis.contains(s), "{s}: {synopsis}");
        }
        for s in [
            "--cpu-engine picks what runs the guest's user code",
            "--lane-check compares",
            "--lane-rings picks how the lane's CPUs reach the kernel",
            "[host] lane:",
            "hypervisor entitlement",
        ] {
            assert!(flat.contains(s), "{s}");
        }
    }

    #[test]
    fn input_script() {
        assert_eq!(
            parse_input_script(r"ls\n{2}poweroff\n"),
            Ok(vec![
                Step::Send(b"ls\n".to_vec()),
                Step::Wait(2.0),
                Step::Send(b"poweroff\n".to_vec())
            ])
        );
        assert_eq!(
            parse_input_script("^C{0.5}"),
            Ok(vec![Step::Send(vec![3]), Step::Wait(0.5)])
        );
        assert_eq!(
            parse_input_script(r"{4}echo x\n{sync}{3}poweroff -f\n"),
            Ok(vec![
                Step::Wait(4.0),
                Step::Send(b"echo x\n".to_vec()),
                Step::Sync,
                Step::Wait(3.0),
                Step::Send(b"poweroff -f\n".to_vec())
            ])
        );
        assert_eq!(parse_input_script("{sync}"), Ok(vec![Step::Sync]));
        assert_eq!(
            parse_input_script(r"{save=a.kwsnap}x{suspend=../b c}"),
            Ok(vec![
                Step::Save("a.kwsnap".into()),
                Step::Send(b"x".to_vec()),
                Step::Suspend("../b c".into())
            ])
        );
        // No file: not a token, as in js/cli.ts.
        assert_eq!(
            parse_input_script("{save=}"),
            Ok(vec![Step::Send(b"{save=}".to_vec())])
        );
        // Not a token: literal text, as in js/cli.ts.
        assert_eq!(
            parse_input_script("a{b}c{sync=1}{Sync}"),
            Ok(vec![Step::Send(b"a{b}c{sync=1}{Sync}".to_vec())])
        );
        for t in ["{fb=x.ppm}", "{key=a}", "{rel=1,2}"] {
            assert!(
                parse_input_script(t)
                    .unwrap_err()
                    .contains(&t[1..t.len() - 1].split('=').next().unwrap().to_string())
            );
        }
    }

    #[test]
    fn restore_flag() {
        let Parsed::Run(c) = p(&["k", "--restore", "a.kwsnap"]) else {
            panic!()
        };
        assert_eq!(c.restore, Some(PathBuf::from("a.kwsnap")));
        // The snapshot's distro, until --distro or no restore.
        assert!(c.distro_from_snapshot);
        assert!(!c.opts.distro_is_default);
        assert_eq!(c.opts.cpus, 0);
        let Parsed::Run(c) = p(&["k", "--restore", "a", "--distro", "none"]) else {
            panic!()
        };
        assert!(!c.distro_from_snapshot);
        let Parsed::Run(c) = p(&["k"]) else { panic!() };
        assert_eq!((c.restore, c.distro_from_snapshot), (None, false));
        assert!(refused(&["k", "--restore", "a", "--restore", "b"]).contains("twice"));
        assert!(refused(&["k", "--restore", ""]).contains("--restore"));
        assert!(refused(&["k", "--restore"]).contains("--restore needs a value"));
    }

    #[test]
    fn rel_names_a_file_as_js_does() {
        let cwd = Path::new("/w/x");
        assert_eq!(rel_typed(Path::new("a.kwsnap"), cwd), "a.kwsnap");
        assert_eq!(rel_typed(Path::new("../a"), cwd), "../a");
        assert_eq!(rel_typed(Path::new("/w/x/d/a"), cwd), "d/a");
        assert_eq!(rel_typed(Path::new("/q/a"), cwd), "../../q/a");
        assert_eq!(rel_typed(Path::new("/w/x"), cwd), "/w/x");
    }

    #[test]
    fn input_script_edges() {
        assert_eq!(
            parse_input_script("{1.}{.5}{x}{fb=}"),
            Ok(vec![
                Step::Wait(1.0),
                Step::Wait(0.5),
                Step::Send(b"{x}{fb=}".to_vec())
            ])
        );
        assert_eq!(parse_input_script(""), Ok(vec![]));
        assert_eq!(
            parse_input_script("{{1}"),
            Ok(vec![Step::Send(b"{".to_vec()), Step::Wait(1.0)])
        );
        assert!(parse_input_script("{1.2.3}").unwrap_err().contains("1.2.3"));
    }
}
