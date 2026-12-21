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

## The key and `--server`

The key goes to whatever `--server` names, and the agent fills `--server` on each call, so a
model steered by text in a sandbox's output can name any server. Bound it in the agent's
permission card:

- The card's network grant must pin the server's host and port
  (`network() @ ?agent : connect : <host>:<port>`, as in Acceptance below). Golem checks each
  HTTP send against the card's grants, so the key can reach only the hosts the card allows.
- Never use Golem's default card with this tool: its network grant is a wildcard, so an agent
  could send the key to any server.
- The tool refuses plain `http://` to a host that is not loopback (127.0.0.0/8, `::1` or
  `localhost`), so the key never crosses a network in clear text. `https://` may name any
  host: there the card is the only bound.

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
  lines (`127.0.0.1:7878` is the server, pinned as the section above asks):

  ```
  tool(?component/compute) @ ?agent : invoke : *
  network() @ ?agent : connect : 127.0.0.1:7878
  config(?agent) @ ?agent : read : compute_key
  secret(?env) @ ?agent : hold : compute_key
  secret(?env) @ ?agent : reveal : compute_key
  ```

### A local Golem without npm

The acceptance ran on a Golem built from source at b1031f68. Its `cargo make` tasks also build
the three built-in tools that need npm, so build it without them:

1. In the Golem checkout, build the server and the CLI with plain cargo:
   `cargo build -p golem --bin golem -p golem-cli --bin golem-cli`.
2. Build the five Rust built-ins with that `golem-cli`, in each of `builtin-tools/bash`,
   `builtin-tools/filesystem-tools`, `builtin-tools/python`, `builtin-tools/web-fetch` and
   `plugins/otlp-exporter`: `golem-cli build -P release --force-build --yes`, then
   `golem-cli exec -P release copy`, which puts the `.wasm` where the server looks
   (`builtin-artifacts.json`). `python` and `web-fetch` need `GOLEM_RUST_PATH` set to the
   checkout's `sdks/rust/golem-rust`.
3. The three npm built-ins, `git_tool`, `javascript_tools` and `typescript_tools`, need npm. The
   published v1.6.1 components do not provision at b1031f68 (their `golem:agent/guest` is
   older). Without npm, build Rust stand-ins (`wasm32-wasip2` components made with
   `golem-rust`'s `tool_definition`) with the same tool names and versions as their sources
   at that commit: `git` 0.1.15 (`builtin-tools/git`), `node` 0.1.10 and `npm` and `npx`
   10.9.9+golem.9 (`builtin-tools/js-ts-tools/javascript-tools`), and `tsc` 5.9.2+golem.9
   (`builtin-tools/js-ts-tools/typescript-tools`). A stand-in only answers that the tool is
   not there; no scenario uses these tools. Point the server's config at them:

   ```toml
   [advanced.registry_service.builtin_artifacts.source_overrides.git_tool]
   url = "file:///path/to/stand-ins/git_tool.wasm"

   [advanced.registry_service.builtin_artifacts.source_overrides.javascript_tools]
   url = "file:///path/to/stand-ins/javascript_tools.wasm"

   [advanced.registry_service.builtin_artifacts.source_overrides.typescript_tools]
   url = "file:///path/to/stand-ins/typescript_tools.wasm"
   ```

4. Start it with `golem server run --data-dir <folder> --config <that config>` (add
   `--clean --yes` for a fresh start).
