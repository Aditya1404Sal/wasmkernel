# Using wasmkernel

This guide starts where the [quick start](../README.md#quick-start) ends: you have the kernel set in `kernels/`, and `cargo run --release` printed `42`. Each part below answers one question and stands alone.

## Pick your way in

| You have | Use | Where to read |
|---|---|---|
| A Rust program | the `wasmkernel-sandbox` crate | this guide |
| A program in another language | `wasmkernel-server`, over HTTP | [Without Rust](#without-rust) |
| An agent built as a wasm component | `wasmkernel-guest`, on a host with `wasmkernel-wit` | [its README](../crates/wasmkernel-guest/README.md) |
| A Golem agent | the tool `compute` | [its README](../integrations/golem-compute/README.md) |
| Only a terminal | the `wasmkernel` command | [A Linux shell](#a-linux-shell-in-your-terminal) |

## Four words

- **Base**: a Linux machine that is booted and prepared once. Every new sandbox is a copy of it.
- **Sandbox**: one running copy, with a name you choose. Its files, processes and shell variables are its own.
- **Save**: a sandbox written to disk. It comes back under the same name, also in a later process.
- **Owner**: one user of your service. Two owners can use the same sandbox name and never meet.

## Set it up once

Make one `Sandboxes` when your program starts, and keep it. A clone is cheap and shares the same sandboxes.

```rust,no_run
use wasmkernel_sandbox::{Config, Egress, Error, KernelSet, Kernels, Sandboxes};

fn start() -> Result<Sandboxes, Error> {
    let sandboxes = Sandboxes::new(Config {
        kernels: Kernels::Set(KernelSet::from_dir("kernels")?),
        prepare: "/etc/kw-apk-enable && apk add python3 git".into(),
        egress: Egress::allow_hosts(["dl-cdn.alpinelinux.org"]),
        save_dir: Some("saves".into()),
        ..Default::default()
    })?;
    sandboxes.prepare()?; // builds the base now, so the first user does not wait for it
    Ok(sandboxes)
}
```

Set `save_dir` even if you never call `save`: the base is kept there too, so the next start of your program does not build it again.

## Run a command and read its result

A script that fails is not an `Err`. `Err` means that the sandbox could not run it.

```rust,no_run
use std::time::Duration;
use wasmkernel_sandbox::{Error, Exit, Limits, Sandbox};

fn check(sb: &Sandbox) -> Result<(), Error> {
    let out = sb.run("python3 test.py", Limits::time(Duration::from_secs(10)))?;
    match out.exit {
        Exit::Status(0) => println!("passed"),
        Exit::Status(code) => println!("failed with {code}: {}", String::from_utf8_lossy(&out.stderr)),
        Exit::Signal(n) => println!("ended by signal {n}"),
        Exit::TimedOut => println!("took more than 10 s"),
        Exit::Interrupted => println!("stopped by us"),
    }
    if out.truncated {
        println!("there was more output than the cap");
    }
    Ok(())
}
```

`Limits::default()` is 60 s, and up to 1 MiB for each of stdout and stderr. `Config::limits` changes the defaults and sets the most that a call can ask for.

## Set the folder, variables, input and user

```rust,no_run
use wasmkernel_sandbox::{Cmd, Error, Limits, Sandbox};

fn count(sb: &Sandbox) -> Result<String, Error> {
    let cmd = Cmd::new("echo \"$GREETING from $(pwd)\"; wc -l")
        .cwd("/tmp")
        .env("GREETING", "hello")
        .stdin("one\ntwo\n");
    let out = sb.run(cmd, Limits::default())?; // "hello from /tmp", then "2"
    sb.run(Cmd::new("echo 127.0.0.1 db.local >> /etc/hosts").root(), Limits::default())?;
    Ok(String::from_utf8_lossy(&out.stdout).into_owned())
}
```

Commands run as the normal user `user`. `.root()` runs one as root.

A sandbox remembers its shell between commands, as a terminal does: after `cd /tmp` and `export A=1`, the next command starts in `/tmp` with `A` set. What `.cwd` and `.env` set stays too. `Cmd::fresh()` starts a command without that memory. A command that was stopped or ran out of time does not change it.

## Show output while a command runs

```rust,no_run
use std::io::Write;
use wasmkernel_sandbox::{Error, Exit, Limits, Sandbox, Stream};

fn show(sb: &Sandbox) -> Result<Exit, Error> {
    sb.run_with("for i in 1 2 3; do echo $i; sleep 1; done", Limits::default(), |stream, bytes| {
        let _ = match stream {
            Stream::Stdout => std::io::stdout().write_all(bytes),
            Stream::Stderr => std::io::stderr().write_all(bytes),
        };
    })
}
```

## Start a command and stop it later

```rust,no_run
use std::time::Duration;
use wasmkernel_sandbox::{Error, Exit, Limits, Sandbox};

fn with_server(sb: &Sandbox) -> Result<(), Error> {
    let server = sb.spawn("python3 -m http.server 8000", Limits::time(Duration::from_secs(300)))?;
    let wait = "until wget -qO- http://127.0.0.1:8000/; do sleep 0.2; done"; // Python needs a moment
    let page = sb.run(wait, Limits::time(Duration::from_secs(20)))?;
    println!("{} bytes", page.stdout.len());
    server.kill();
    assert_eq!(server.wait()?, Exit::Interrupted);
    Ok(())
}
```

- Keep the value that `spawn` returns: when you drop it, the command is killed.
- `sb.interrupt()` stops every command in the sandbox, from any thread.
- A sandbox runs up to 4 commands at once (`limits.max_running_per_sandbox`).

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

## Copy files in and out

```rust,no_run
use wasmkernel_sandbox::{Error, Limits, Sandbox, Who};

fn convert(sb: &Sandbox, input: &[u8]) -> Result<Vec<u8>, Error> {
    sb.write_file("in.txt", input, Who::User)?;
    sb.run("tr a-z A-Z < in.txt > out.txt", Limits::default())?;
    sb.read_file("out.txt", Who::User)
}
```

A relative path starts in the user's home, `/home/user`. One file can have up to 16 MiB (`limits.max_file_bytes`). For a folder, pack it on one side and unpack it on the other: write `src.tar`, then run `tar xf src.tar`.

## Install packages

Put what every sandbox needs into `Config::prepare`. It runs once, as root, in the base, so no sandbox waits for it. `/etc/kw-apk-enable` adds Alpine's `community` packages to the `main` ones, and `egress` must allow the mirror, as in [Set it up once](#set-it-up-once).

A sandbox can also install a package for itself: run `apk add jq` with `.root()`, and with the mirror allowed.

If you change `prepare`, the next start builds a new base. Sandboxes that you saved before still come back with what they had.

## Open the network

By default a sandbox has no network and no name lookups. Allow the hosts it needs:

```rust,no_run
use wasmkernel_sandbox::Egress;

fn hosts() -> Egress {
    Egress::allow_hosts(["dl-cdn.alpinelinux.org", "pypi.org", "*.pythonhosted.org"])
}
```

To decide per user, per port or from a database you keep in memory, use a closure. It is asked before each connection and each lookup:

```rust,no_run
use std::sync::Arc;
use wasmkernel_sandbox::Egress;

fn by_user() -> Egress {
    Egress::Policy(Arc::new(|req| {
        let mirror = req.host == "dl-cdn.alpinelinux.org"; // `prepare` needs it; its owner is ""
        let paid = req.owner == "alice" && matches!(req.scheme, "https" | "dns");
        println!("{} asks for {}:{}", req.owner, req.host, req.port);
        mirror || paid
    }))
}
```

The closure must answer at once: it must not block or look up a name. A lookup arrives as scheme `dns` with port 0. Before you allow a host on a shared CDN, read what a rule by name can and cannot see in [the crate's README](../crates/wasmkernel-sandbox/README.md#config).

## Try two ideas from the same point

`fork` copies a running sandbox in about 35 ms: files, processes and memory. Both go on from there.

```rust,no_run
use wasmkernel_sandbox::{Error, Limits, Sandbox};

fn try_both(sb: &Sandbox) -> Result<(), Error> {
    sb.run("echo start > plan.txt", Limits::default())?;
    let other = sb.fork("task-42-b")?;
    sb.run("echo A >> plan.txt", Limits::default())?;
    other.run("echo B >> plan.txt", Limits::default())?;
    // plan.txt is now "start A" in one sandbox and "start B" in the other
    other.close()
}
```

`fork` and `save` answer `Error::Busy` while a command runs in the sandbox. Wait for it, or stop it first.

## Keep a sandbox after a restart

```rust,no_run
use wasmkernel_sandbox::{Error, Limits, Opened, Sandboxes};

fn resume(sandboxes: &Sandboxes) -> Result<(), Error> {
    let sb = sandboxes.open("task-42")?;
    if sb.opened() == Some(Opened::Fresh) {
        sb.run("git init project", Limits::default())?; // only the first time
    }
    sb.save()?;
    for info in sandboxes.list()? {
        println!("{} {:?} {:?} bytes", info.name, info.state, info.saved_bytes);
    }
    Ok(())
}
```

- `open` finds the running sandbox of that name, or restores its save, or makes a new one from the base. `opened()` tells which.
- `save` keeps the sandbox as it is at that moment. Later changes are lost at a restart until you save again.
- After 30 minutes without a call, an idle sandbox is saved and its machine stops. The next call brings it back. `Config::idle` changes this.
- `close` stops a sandbox without saving it. `delete_saved` removes its save. `Sandboxes::shutdown` closes all of them at the end of your program.

## Serve several users

Give each user an owner. The key is also the name of their folder of saves, so use the same key each time.

```rust,no_run
use wasmkernel_sandbox::{Error, OwnerSpec, Sandboxes};

fn two_users(sandboxes: &Sandboxes) -> Result<(), Error> {
    let user = |key: &str| {
        sandboxes.owner(OwnerSpec {
            save_key: key.into(),
            ..Default::default()
        })
    };
    let (alice, bob) = (user("alice")?, user("bob")?);
    alice.open("work")?;
    bob.open("work")?; // another sandbox, also named "work"
    Ok(())
}
```

`Config::limits` also caps how many sandboxes each owner can have at once (4) and can keep saved (8), and how many run in the whole process (16).

## Give it a bigger disk

Without a data disk, the files that a sandbox writes live in its memory, up to about half of `Config::memory_mib`. Set `Config::data_disk_mib` (1024 to 32768) to give each sandbox a disk of its own instead. The disk is a sparse file, so it takes only the space that is used. It needs `save_dir`.

## From async code

Every call blocks its thread. In an async program, make the call on a blocking thread, for example with `tokio::task::spawn_blocking`. `Sandboxes`, `Owner` and `Sandbox` can be cloned into it. To wait for many commands without a thread for each, poll them: see [Async embedders](../crates/wasmkernel-sandbox/README.md#async-embedders).

## Without Rust

`wasmkernel-server` gives the same sandboxes over HTTP on your own machine. [Its README](../crates/wasmkernel-server/README.md) shows how to start it, every call and every error. From Python, with nothing to install:

```python
import base64, json, urllib.request, uuid

def call(method, path, body=None):
    request = urllib.request.Request(
        "http://127.0.0.1:7878/v1" + path,
        method=method,
        data=json.dumps(body).encode() if body is not None else None,
        headers={
            "Authorization": "Bearer test-a-key",
            "Content-Type": "application/json",
            "Idempotency-Key": str(uuid.uuid4()),
        },
    )
    with urllib.request.urlopen(request) as answer:
        text = answer.read()
    return json.loads(text) if text else None

call("POST", "/sandboxes", {"name": "demo"})
result = call("POST", "/sandboxes/demo/run", {"script": "uname -sm"})
print(base64.b64decode(result["stdout_b64"]).decode())  # Linux aarch64
call("DELETE", "/sandboxes/demo")
```

## A Linux shell in your terminal

From a clone of this repository, with the kernel set of the quick start in `kernels/`:

```sh
cargo run --release -p wasmkernel -- --kernel kernels/smp.wasm --distro kernels/alpine.erofs --cpus 2
```

Ctrl-] quits. `--mount DIR:/mnt/work` shows a folder of your computer in the guest, `--forward 8000:80` opens a port of the guest on your computer, and `--help` lists the rest.

## When something goes wrong

| You see | Why | What to do |
|---|---|---|
| `busy` from `save` or `fork` | A command still runs in the sandbox. | Wait for it, or call `interrupt`. |
| `limit-reached: ...` | A cap of `Config::limits`; the word after it says which. | Close or delete a sandbox, or raise that cap. |
| `no-such-sandbox` | No sandbox of that name runs: it was closed, or never opened. | Call `open`. |
| `sandbox-ended: ...` | Its machine stopped, for example because a script ran `poweroff`. | `open` the name again: its last save, or a new sandbox. |
| `restore-failed: ...` | The text says why. Most often the config now has another CPU count or kernel set. | Use the config it was saved with, or `delete_saved` it. |
| `file-error: ...` | The guest's own message, such as a missing file. | Check the path and the user. |
| A host name does not resolve | `egress` does not allow it. | Add the host to `allow_hosts`. |
| `apk`: `Permission denied` | It ran as the normal user. | Use `.root()`, or put it in `prepare`. |
| `apk`: `no such package` | The package is in `community`. | Run `/etc/kw-apk-enable` first, as root. |
| The first start takes seconds | It compiles the kernel and builds the base. | Normal, once. Set `save_dir`, and call `prepare` at the start. |
| The kernel set download fails | The machine cannot reach GitHub, for example behind a proxy. | Fetch the files by hand, as in the quick start, and use `KernelSet::from_dir`. |
