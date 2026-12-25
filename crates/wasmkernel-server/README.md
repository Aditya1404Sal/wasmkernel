# wasmkernel-server

A local HTTP service that runs wasmkernel sandboxes for several accounts. It listens on the
loopback address of its config and is meant to be called by a tool (for AI agents), not by browsers.

It is for one owner's own accounts. Do not give its keys to other people yet: [SECURITY.md](../../SECURITY.md)
lists what is not hardened.

## Run it

Copy `config.example.toml` and set its two placeholder paths, `state_dir` and the kernel set's
folder under `[kernel_sets]`, then:

```sh
cargo run --release -p wasmkernel-server -- --config my-config.toml
```

The config (see `config.example.toml`) names the `listen` address, the `state_dir`, the kernel
sets, the templates, the plans and the accounts. An account holds the SHA-256 of its key as
lowercase hex (`printf %s "$KEY" | shasum -a 256`); the example's keys `test-a-key` and
`test-b-key` are for local tests only.

## Calling it

Every call carries `Authorization: Bearer <key>`. A call that changes state (POST, PUT, DELETE)
should carry an `Idempotency-Key`: the service keeps the answer to each key for 24 hours, a repeat
of the same request gets that answer and never runs twice, a repeat of a request still running
waits for it, and the same key on another request is `422 idempotency-key-reused`. Without the
header a call just runs. `500` and `503` answers are not kept, so a retry can fix them.

Create a sandbox, then run a command in it:

```sh
curl -sS -X POST http://127.0.0.1:7878/v1/sandboxes \
  -H 'Authorization: Bearer test-a-key' -H 'Idempotency-Key: demo-1' \
  -H 'Content-Type: application/json' -d '{"name":"demo","template":"minimal"}'
# {"cpus":2,"created_at":1797715426,"disk_mib":1024,"expires_at":1797717226,"idle_minutes":30,"keep":false,"memory_mib":512,"name":"demo","state":"running","template":"minimal"}

curl -sS -X POST http://127.0.0.1:7878/v1/sandboxes/demo/run \
  -H 'Authorization: Bearer test-a-key' -H 'Idempotency-Key: demo-2' \
  -H 'Content-Type: application/json' -d '{"script":"echo hello; uname -sm"}'
# {"blocked":[],"duration_ms":229,"exit":{"code":0,"kind":"status"},"stderr_b64":"","stdout_b64":"aGVsbG8KTGludXggYWFyY2g2NAo=","truncated":false}
```

## API

| Call | Body | Answer |
|---|---|---|
| `POST /v1/sandboxes` | `{name?, template?, cpus?, memory_mib?, disk_mib?, idle_minutes?, keep?}` | 201 sandbox |
| `GET /v1/sandboxes` | | `{"sandboxes": [sandbox]}` |
| `GET /v1/sandboxes/{name}` | | sandbox |
| `POST /v1/sandboxes/{name}/run` | `{script, cwd?, env?: {k: v}, stdin_b64?, timeout_ms?, as_user?}` | `{exit: {kind, code}, stdout_b64, stderr_b64, truncated, duration_ms, blocked: [{host, port}]}` |
| `PUT /v1/sandboxes/{name}/files?path=` | raw bytes | `{"bytes": n}` |
| `GET /v1/sandboxes/{name}/files?path=` | | raw bytes (`application/octet-stream`) |
| `POST /v1/sandboxes/{name}/fork` | `{new_name?}` | 201 sandbox |
| `POST /v1/sandboxes/{name}/keep` | | `{"kept": true, "saved_bytes": n}` |
| `DELETE /v1/sandboxes/{name}` | | 204 |
| `GET /v1/account` | | `{id, plan: {caps}, use: {live, kept, kept_bytes, cpus, memory_mib, disk_mib}}` |

A sandbox is `{name, template, cpus, memory_mib, disk_mib, idle_minutes, keep, state, created_at,
expires_at}`. Times are Unix seconds; `expires_at` is `null` for a kept sandbox. `exit.kind` is
`status`, `signal`, `timed_out` or `interrupted`; `code` is the status or signal number, else `null`.

Errors are `{"error": {"kind", "message"}}`:

| Status | Kinds |
|---|---|
| 400 | `over-cap`, `out-of-range`, `unknown-template`, `bad-name`, `file-error` |
| 401 | `unauthorized` |
| 404 | `not-found` (also another account's sandbox) |
| 409 | `name-taken`, `busy` |
| 422 | `idempotency-key-reused` |
| 429 | `quota` |
| 500 | `internal` (the detail goes to the server's stderr only) |
| 503 | `server-full` |

Request bodies may be up to about 22 MiB: a file or stdin of the library's 16 MiB cap, as base64
for stdin.

## Lifetimes, caps and usage

A temporary sandbox is deleted once it has been idle for its `idle_minutes`, or at its plan's
`max_age_secs`; a kept one stays until `DELETE`. A restart drops every temporary sandbox and
keeps the kept ones, each on the kernel set it was made with, so keep that set in `[kernel_sets]`
while a kept sandbox uses it. SIGINT or SIGTERM stops the server cleanly: no new request, the open
ones end and their keyed answers are stored, then every running kept sandbox is saved.

A live sandbox is a temporary one, or a kept one whose machine runs. A create or fork that would
take the live sandboxes over the server's `max_cpus`, `max_memory_mib` or `max_disk_mib` is
`503 server-full`; over the plan's `max_live`, or a keep over `max_kept` or `max_kept_bytes`
(bytes on disk), is `429 quota`, with the numbers in the message.

Usage goes to `<state_dir>/usage/YYYY-MM-DD.jsonl` (the UTC day), one JSON line per event:
`{"at", "event", "account", "name", "cpus", "memory_mib", "disk_mib", "duration_ms"?,
"kept_bytes"?}`, `at` in Unix seconds. The events are `create`, `delete`, `keep`, `run` (with its
duration) and a `sample` of each live sandbox every minute (with a kept one's bytes).

A `registry.json` that does not parse is left as it is, with a copy beside it
(`registry.json.bad-<unix seconds>`): until it is fixed, the service finds no sandbox and makes
none.
