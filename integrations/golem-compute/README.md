# The Golem tool `compute`

A Golem component tool that lets Golem agents use wasmkernel sandboxes: it calls the HTTP API of
`crates/wasmkernel-server` (see its README). It is a user tool, published by `toolReleases` in
`golem.yaml`; it is not part of the root workspace.

## Build

```sh
cargo +stable test --lib                                  # the unit tests, on the host
cargo +stable build --target wasm32-wasip2 --release      # target/wasm32-wasip2/release/wasmkernel_compute.wasm
golem build                                               # the same build, through golem.yaml
```

## Commands

Every command takes the account's key as the secret `--api-key` and an optional `--server`
(default `http://127.0.0.1:7878`).

| Command | Arguments | Does |
|---|---|---|
| `create` | `--template`, `--cpus`, `--memory-mib`, `--disk-mib`, `--idle-minutes`, `--name`, `--keep` | makes and starts a sandbox; without `--name` the server picks `sb-` and 8 hex digits |
| `run` | `name`, `script`; `--timeout-ms`, `--cwd`, `--env KEY=VALUE` (repeated), `--stdin`, `--as-user` | runs a shell script; returns the exit, stdout and stderr as text (`*_binary` when not UTF-8), truncated, duration and the refused hosts |
| `write-file` | `name`, `path`, `content`; `--base64` | writes a file as root; returns the bytes written |
| `read-file` | `name`, `path`; `--base64` | reads a file; base64 when asked or when it is not UTF-8 |
| `fork` | `name`, `new-name`? | a new temporary sandbox from the source's state now |
| `keep` | `name` | saves the sandbox, which stays until `delete`; returns the saved bytes |
| `delete` | `name` | deletes the sandbox and its saved state |
| `list` | | the account's sandboxes with their settings and state |

Each command records its result with Golem's durability, so a replay returns it without calling
the server again; the key is revealed only when the call runs. Golem adds an `idempotency-key`
header to every outgoing request, so a retry of a call gets the server's first answer. The
server's error kinds become `ComputeError` cases: setting and name errors are usage errors
(exit 2), the rest runtime errors (exit 1).
