# wasmkernel-sandbox

Named Linux sandboxes with no async runtime. Each sandbox is a wasmkernel machine with 1 to 16 CPUs. It starts from one prepared base, runs commands with time limits and streamed output, takes files in and out as bytes, saves, and comes back after a restart. `fork` branches a running sandbox into a new one, and both run on. Owners keep their sandboxes apart.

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

    let sb = sandboxes.open("task-42")?; // about 25 ms from the base in memory
    let out = sb.run("python3 -c 'print(6 * 7)'", Limits::time(Duration::from_secs(5)))?;
    print!("{}", String::from_utf8_lossy(&out.stdout));

    let copy = sb.fork("task-42-b")?; // about 35 ms; the parent pauses about 10 ms
    copy.run("echo only in the copy > /root/note", Limits::default())?;

    sb.save()?; // survives a restart
    Ok(())
}
```

The [quick start](../../README.md#quick-start) shows how to get the kernel set and add the crate, and the [usage guide](../../docs/usage.md) has a recipe for each task. The numbers and their sources are in the [top README](../../README.md#what-it-costs) and in the crate docs (`cargo doc -p wasmkernel-sandbox --open`).

## Config

- `kernels`: `Kernels::Set(KernelSet)` for files you have, or `Kernels::Download(Download)` for the pinned set.
- `cpus`: 1 to 16. The default is 2.
- `memory_mib`: 256 to 4096. The default is 512.
- `prepare`: run once as root in the base, exactly as given. The library adds nothing before it, so a `prepare` that installs from Alpine's `community` packages starts with `/etc/kw-apk-enable &&`. The default is empty.
  Before it the base sets the guest's `kernel.threads-max` (32 below `limits.max_tasks`) and RCU's `jiffies_till_first_fqs` to 0, so a fork or save right after a command does not wait for RCU grace periods at 2 or more CPUs.
- `egress`: `Egress::None` (the default: no connection and no DNS), `Egress::allow_hosts([...])` (exact names, or `*.` for subdomains) or `Egress::Policy(..)`, a closure that runs on the machine's `net-policy` threads and must not block. `prepare` needs `egress` to reach the package mirror.
  - A rule by name binds the first request of a connection only: the library sniffs the first TLS ClientHello's SNI or HTTP request's Host and connects there. Later requests on a kept-alive HTTP connection, and the Host inside TLS, are not seen, so allowing a CDN-hosted name can reach other sites on that CDN.
  - The base's `prepare` has no owner and is no sandbox: its requests carry an empty `owner` and `sandbox`. A `Policy` that decides by owner must allow them, or `prepare` cannot reach its mirror.
  - DNS: each lookup is asked too, before it leaves the host. `allow_hosts` lets a guest look up only the names it lists; any other name is NXDOMAIN and never reaches the host's resolver. A `Policy` closure gets the lookup as scheme `dns` with port 0, and false is NXDOMAIN; a closure that allows everything lets every lookup reach the host's resolver. (Node's host and the wasmkernel CLI ask nothing for a lookup.)
- `save_dir`: where `save` writes. Without it, nothing is saved, an idle sandbox is stopped, and each process builds its base again.
- `base_dir` and `build_base`: where the base's files are (`<base_dir>/v1/base/`; the default is `save_dir`), and whether a process builds the base when that folder has none (the default). Several processes can share one `base_dir`: one builds the base there, the others set `build_base` to false, only read it (the folder may be read only), and get `Error::NoBase` while it has none.
- `cache_dir`: the compiled kernel and downloaded sets. The default is the wasmkernel cache folder. `Sandboxes::precompile(config)` writes the compiled kernel there for processes of other uids to read (mode 0644 in 0755 folders).
- `guest_state_dir`: where the shell state lives in the guest. The default is `/run/wasmkernel-sandbox`. An embedder can set its own.
- `log_prefix`: the first word of the library's log lines. The default is `wasmkernel-sandbox`. An embedder can set its own.
- `limits`: `HostLimits`, the host's caps on sandboxes, saved states, running commands, time, output, file size, guest tasks (`max_tasks`, 512 by default, at least 128 + 16 per CPU) and more. Each time limit, and `prepare_time_limit`, is above zero and at most 365 days.
- `idle`: after 30 minutes (the default) an idle sandbox is suspended: it is saved and its machine stops. The next call restores it.

## Shell state

Each command runs in its user's shell state: the working folder, the variables and the umask stay from one command to the next. An `EXIT` trap writes the state back when the command ends. So:

- A command killed for its time limit or by an interrupt writes no state; the state from before it stays.
- A script that sets its own `EXIT` trap, or ends in `exec`, writes no state either.
- With commands at once, the last to end wins.
- Removing `guest_state_dir` in the guest stops all state writes. `Cmd::fresh` ignores the kept state.

## Reach a program in a sandbox

`connect` gives a byte stream to a TCP port inside the sandbox. It opens no port on the host.

```rust,no_run
use std::io::{Read, Write};
use std::thread;
use std::time::{Duration, Instant};
use wasmkernel_sandbox::{Error, Limits, Sandbox};

fn front_page(sb: &Sandbox) -> Result<String, Box<dyn std::error::Error>> {
    let start = "setsid python3 -m http.server 8080 >/tmp/http.log 2>&1 </dev/null &";
    sb.run(start, Limits::default())?; // returns at once; the server runs on
    let until = Instant::now() + Duration::from_secs(10);
    let mut stream = loop {
        match sb.connect(8080, Duration::from_secs(5)) {
            // Python listens a few seconds after the command returns.
            Err(Error::ConnectRefused(_)) if Instant::now() < until => {
                thread::sleep(Duration::from_millis(200));
            }
            other => break other?,
        }
    };
    stream.set_read_timeout(Some(Duration::from_secs(10)))?;
    stream.write_all(b"GET / HTTP/1.0\r\n\r\n")?;
    let mut page = String::new();
    stream.read_to_string(&mut page)?;
    Ok(page)
}
```

- Start a server with `setsid PROGRAM ARGS >LOG 2>&1 </dev/null &`, all of it. `LOG` is `/dev/null` or a file in the sandbox.
  - Without `setsid`, the server dies when its start command is stopped by its time limit, by `interrupt` or by a dropped `spawn` handle: the command's whole process group is killed.
  - Without the three redirections, the server writes to the command's pipes, which nobody reads once the command has returned. Python's server then answers no request.
  - `nohup PROGRAM &` is not enough, and this BusyBox has no `setsid -f`.
- A server can listen some time after its start command returns. Until then `connect` answers `Error::ConnectRefused`, so retry for a bounded time, as above, and do not sleep a fixed time: Python's `http.server` listens 2.3 to 3.8 s after its start command returns.
- `Error::ConnectTimedOut` means the connect did not finish within its timeout, for example to a server that accepts no more connections. kwtty caps a guest connect at about 10 s, so a longer timeout still fails at about 10 s.
- While a stream is open, the sandbox is not suspended or stopped for being idle, and each read and write counts as a use.
- A server started this way keeps running through `save`, a restore in a later process and an idle suspend. The first connect after them reaches it.
- `save` and `fork` do not wait for open streams, and such a stream runs on in the sandbox it came from. In the restored sandbox, and in the fork's new one, the guest's end of that connection is closed, so a server that takes one connection at a time takes the next one.

## Async embedders

`Running::poll_wait`, `poll_output` and `OutputStream::poll_read` take a `Context`. Its waker may be called on the keeper thread, on the machine's threads (its channel thread, or the thread that tells its exit), on the thread of a call that ends the command (`kill`, `interrupt`), or on the thread that calls `shutdown` or drops the last handle, so it must not block. The `tracing` subscriber is called on the library's and the machine's threads too.

## Owners

`Sandboxes::open`, `list` and `delete_saved` act for a default owner. For several tenants, make an owner per tenant with `Sandboxes::owner(OwnerSpec { save_key, labels })`. A sandbox name in one owner is not reachable from another. Saved states are kept under the owner's `save_key`, so the same key finds them in a later process.

## Operators

- A failed save of an idle sandbox keeps the sandbox running, and the library logs `<log_prefix>: <name> idle: <why>; it keeps running`.
- A suspended sandbox whose saved file is missing answers `restore-failed`. `delete_saved` clears it.

## Rules for the code

No `unsafe`, no async runtime, no panic hook, and no panic on a guest, file or network byte. The thread and lock rules are in [AGENTS.md](../../AGENTS.md) (SB1 to SB6).
