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
the server again; the key is revealed only when the call runs. At the Golem version the acceptance
ran on (b1031f68), the agent's oplog records the request with its `authorization` header, so
anyone who can read the oplog can read the key. The server's error kinds become `ComputeError`
cases: setting and name errors are usage errors (exit 2), the rest runtime errors (exit 1).

Idempotency: `create`, `run`, `write-file`, `fork`, `keep` and `delete` take a key from Golem
(`generate_idempotency_key`, which the oplog records) before their durable block and send it as
`Idempotency-Key`; `list` and `read-file` send none. Golem adds no key of its own when the
request has one. In the acceptance, Golem was killed during a `run` and during a `create`: after
the restart each call was sent again with the same key, the server ran it once, and the agent got
the first answer.

## Acceptance

`acceptance/` runs the spec's eight scenarios on a local Golem: `config.toml` is the
`wasmkernel-server` config (accounts `test-a` and `test-b`, plan `dev`), `agent/` is the test
agent `ComputeTester`, and `run.sh` calls it and prints PASS or FAIL per scenario. `run.sh`
starts nothing; its header lists what must run first and the hooks it calls to restart the
service and Golem. `run.sh config` prints the service config with the state folder and the
kernel set's folder filled in.

- The agent's `golem-rust` is the one of the Golem checkout whose `golem-cli` builds it, because
  that CLI generates the tool client against it. Cargo takes no variables in a path, so
  `agent/Cargo.toml` names a checkout `golem-wt-compute` beside this repository; change the path
  for another checkout.
- `golem-cli` takes the topmost `golem.yaml` above its folder, so build and deploy the agent with
  `-A acceptance/agent/golem.yaml`.
- An agent that calls the tool with its key in the secret `compute_key` needs these five card
  lines (`127.0.0.1:7878` is the server):

  ```
  tool(?component/compute) @ ?agent : invoke : *
  network() @ ?agent : connect : 127.0.0.1:7878
  config(?agent) @ ?agent : read : compute_key
  secret(?env) @ ?agent : hold : compute_key
  secret(?env) @ ?agent : reveal : compute_key
  ```
