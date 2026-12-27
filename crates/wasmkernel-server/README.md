# wasmkernel-server

A local HTTP service that runs wasmkernel sandboxes for several accounts. It listens on the
loopback address of its config and is meant to be called by a tool (for AI agents), not by browsers.
It also runs as two processes: a router, which serves the API (over HTTPS when it leaves
loopback), and a sandboxes process, which runs each account's sandboxes in a worker process of
its own, confined on Linux to its own uid, files and ports (Two processes, below). The
repository's `deploy/` runs the two as pods on Kubernetes (Kubernetes, below).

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

## Upgrading from 0.1.x

A 0.1.x config and `state_dir` work as they are, with two changes. An account id with a `:` is
refused at start, naming the id: the server joins an account to an environment with `:`, so the
id would mix its sandboxes with another environment's. Renaming an account loses its kept
sandboxes, as their saved states are filed under its id. An account's `hosts` now pass the
host-name rule and the plan's `max_hosts` (Hosts, below): an IP address, or a host past the cap,
is cut, and a create names it in `hosts_cut`.

## Auth modes

Key mode is the `[[accounts]]` keys above; every key's sandboxes live in the environment `default`.
Token mode (`[auth.tokens]`, with `keys = false` for a deployment) takes a short EdDSA token per
call, signed by Golem and checked against its JWKS (`jwks_file`, or `jwks_url`, fetched every 5
minutes). A token lives at most 300 s and is checked once, at the start of the call: a long `run`
is not cut when the token ends. Its claims:

- `iss` and `aud` are the config's `issuer` and `audience`; `tool` is `compute`; `sub` is
  `agent:<id>`.
- `account` and `environment` say whose sandboxes the call reaches. A sandbox is found by account,
  environment and name, so two environments can each have a sandbox `demo`. A token whose
  environment is `default` is `401`: that name is key mode's.
- `plan` names a plan of `[plans]`.
- `hosts` and `network` are that environment's extra hosts and egress (Hosts, below).

A key is tried first; a key that matches no account then goes to the token check.

The test signer makes keys and tokens in Golem's place, for local runs:

```sh
wasmkernel-server test-signer init --dir D        # writes signer.pk8 (mode 0600) and jwks.json
wasmkernel-server test-signer token --dir D --account A --environment E [--plan P] \
  [--hosts h1,h2] [--network mirrors|open] [--ttl-secs N] [--aud X] [--iss X] [--tool X] [--sub X]
wasmkernel-server --config my-config.toml         # with jwks_file = "D/jwks.json"
```

`token` prints one token (five minutes, plan `dev`, unless a flag says otherwise). Send it as the
Bearer value. A deployment checks Golem's JWKS, never this signer's.

### Admin: delete an environment

`DELETE /v1/admin/environments/{id}` deletes every sandbox of the environment, kept ones too, with
its hosts and stored answers, and answers `{"deleted": n}`. It takes an admin credential only; no
account key or agent token passes.

- Token mode: a token whose `sub` is `admin_subject`. The account is the token's `account`. The
  environment `default` is refused with `400 bad-name`.
- Key mode: the admin key (`[auth] admin_key_sha256`, the SHA-256 of a key no account has), with
  `?account=<id>`. This may delete `default`.

A create or fork in an environment that is being deleted is `409 busy`, and so it is for 10
minutes after, with the message "the environment was deleted": past the life of every token issued
before.

### Hosts

The hosts an environment may reach come from the token's `hosts` (key mode: the account's `hosts`)
and are taken at each call; they are kept in `<state_dir>/hosts.json`. A create answers the
list in force as `hosts` and what it cut as `hosts_cut`, `[{host, reason}]`. A host name is
lowercased, has labels of 1 to 63 characters, and its last label starts with a letter; an IP
address, `*` or an empty name is cut as `not-a-host-name`. The plan's `max_hosts` (default 16)
bounds the list; the rest is cut as `over-cap`. The effective network is `open` only when the
plan's network is `open` and the token's claim is `open`; otherwise `mirrors`.

## Two processes: router and sandboxes

With no mode, one process serves the API and runs the sandboxes. `wasmkernel-server router
--config R` serves the same API and keeps the registry, the caps, the usage and the hosts, and
sends each sandbox call to a `sandboxes` process; `wasmkernel-server sandboxes --config S` runs the
sandboxes and serves them to the router on an internal API, each account's in a worker process of
its own.

```toml
[router]                                   # router mode
internal_secret_file = "/run/wasmkernel/internal-secret"
tls_cert = "/run/wasmkernel/tls/tls.crt"   # optional, with tls_key
tls_key = "/run/wasmkernel/tls/tls.key"
[router.sandboxes]                         # host name -> URL; a create goes to the first
"sandboxes-0" = "http://sandboxes-0.sandboxes:7879"

[sandboxes]                                # sandboxes mode
listen = "0.0.0.0:7879"
internal_secret_file = "/run/wasmkernel/internal-secret"
first_uid = 10000                          # the workers' uids: first_uid .. first_uid + uid_count - 1
uid_count = 50000
worker_idle_secs = 600                     # a worker with no live sandbox this long ends
warm_profiles = ["minimal", "node"]        # templates whose bases are built at start; default all
confine = true                             # default on Linux; false elsewhere
allow_unconfined = false
doh = ["https://1.1.1.1/dns-query", "https://8.8.8.8/dns-query"]  # default []: the host's resolver
```

- **Listen.** One process: loopback only. Router: loopback, or any address with `tls_cert` and
  `tls_key` (HTTPS). Sandboxes: `[sandboxes] listen`, any address; the top-level `listen` is not
  read.
- **The internal API.** `POST /internal/v1/<method>`, one per sandbox call. A request without the
  secret in `X-Wasmkernel-Internal` is 403; each answer carries the process's boot id in
  `X-Wasmkernel-Boot`. A secret file with a control character or DEL is refused at start. It is
  plain HTTP: a `[router.sandboxes]` URL is `http://`, and an `https://` one is refused at start.
- **A new `sandboxes` process** runs no call but `boot_id`, `set_egress`, `end` and `synced`
  until the router syncs it: the others answer `new-boot`, unrun and before their body is read
  (the router sends raw bodies with `Expect: 100-continue`, so a refused upload sends none of its
  bytes). The router then reads the process's boot id, ends that host's temporary sandboxes,
  whose machines went with the old process, sends every environment's hosts, sends `synced` with
  that boot id, and sends the refused call once more. A process with another boot id refuses that
  `synced`, and a list that did not reach the host sends no `synced`: either way the call answers
  `409 busy` and the next call syncs again. A router restart drops nothing: its temporary
  sandboxes stay usable.
- **One worker per account.** The `sandboxes` process is a supervisor. It answers `boot_id`,
  `set_egress` and `synced` itself, and sends each other call, by its `X-Wasmkernel-Account`, to
  that account's worker (`wasmkernel-server worker`), started on the account's first call. Each
  account keeps one uid for good, from `first_uid` on, in `<state_dir>/uids.json`; its worker's
  folder is `<state_dir>/workers/<uid>/` (mode 0700, made by the worker; its saves are in it). The supervisor binds the worker's socket at `<state_dir>/run/<uid>.sock`
  (`run/` is 0700) and hands it over as fd 3, so the worker reads no secret; a worker refuses a
  call for another account with 403. Before a new worker's first call the supervisor sends it the
  latest list of each of the account's environments. `states` for an account with no running
  worker is the supervisor's answer, every name `suspended`, so no worker starts for it.
- **One kernel cache and one base per profile, shared.** At start the supervisor compiles the
  kernel of each kernel set into `<state_dir>/shared/cache/` (folders 0755, files 0644; a kernel
  of the config's own set that does not compile fails the start), then builds the base of each
  template of `warm_profiles` with the default settings (2 CPUs, 512 MiB, a 1024 MiB disk). The
  workers only read `shared/`. A worker's `start` that finds no base for its profile answers
  `no-base`; the supervisor then has it built and sends the `start` again, once. A base is built
  by `wasmkernel-server builder --config C --profile KEY --out DIR` (KEY: the base64 of the
  profile's canonical text) in its own `<state_dir>/builds/<builder uid>/<profile id>/`, with
  the mirrors-only network, and leaves its files 0644; the supervisor opens each one without
  following a link, checks that the builder owns it, and copies it into
  `shared/bases/v1/base/` (a clone where the file system can, else a copy that keeps the disk's
  holes; the snapshot last, each through a temporary name), and the builder then removes its
  folder. A builder first removes the build folders that no running builder holds, such as
  a killed builder's. Creates of one profile wait for its one build. A failed build or copy installs
  nothing; a full volume makes the create `503 server-full` "no space left on the sandbox host
  to build the base of this profile".
- **A worker ends** when it has had no live sandbox and no call for `worker_idle_secs`
  (suspended and kept ones stay on disk for the next worker): the supervisor, which counts each
  worker's calls in flight, takes it out of its table and sends it SIGTERM. A call that comes
  meanwhile waits for that end, then starts another worker. A worker also ends when it is
  killed: the next call of its account starts another, and a call that was running in it answers
  `409 busy` "the account's worker restarted; try again", stored like any 409. Its temporary
  sandboxes went with it and answer 404; its kept ones restore from their last save.
  `GET /internal/v1/_workers` (with the secret) lists `[{account, uid, pid, started_at}]`.
- **A host that does not answer** makes the call `409 busy`, which is stored under its
  `Idempotency-Key`, so a retry never runs a command twice. `list` and `show` show its sandboxes
  as `suspended`.
- **Stops.** A router stop leaves the sandboxes running. At SIGTERM the router takes no new
  connection and waits for the calls in flight. A keyed call that the router's end cuts (a crash
  or a kill) runs on in its worker; before such a call is sent the router writes a marker beside
  its idempotency entries, and at its next start each marker with no answer becomes the stored
  answer `409 busy` "the router restarted during this call; it may have run". At SIGTERM a
  `sandboxes` process sends SIGTERM to each worker and builder; each worker saves each running
  sandbox it knows as kept, then stops. The supervisor waits for the calls in flight to end, then
  up to 100 s for the workers, and kills those left.
- **Confinement (Linux).** With `confine = true` the supervisor runs as uid 0 with only the
  `SETUID` and `SETGID` capabilities. It refuses to start (exit 2) when it is not uid 0, when
  `/proc/self/uid_map` does not map the builder's uid (`first_uid - 1`) and the last uid, when
  `uids.json` holds a uid outside the range, or when the landlock ABI is below 4. Each worker
  runs as its account's uid and each builder as `first_uid - 1`, with no other groups and
  `no_new_privs`; they die with the supervisor. A worker reads its config and takes its socket,
  then confines itself before it starts a thread. Landlock lets it read and run the binary and
  the system's libraries, read a few system files, the kernel sets and `shared/`, read and write
  its own folder, and connect over TCP to ports 80 and 443 only. Seccomp answers `EPERM` to
  ptrace, mounts, new namespaces, module and kexec calls, bpf, io_uring, uid changes and the like,
  and to a socket of any family but unix, IPv4, IPv6 and netlink's route protocol (which
  `getifaddrs` needs: a sandbox's network refuses the host's own addresses).
  A builder has the same lists with its build folder to write. `confine = false` on Linux needs
  `allow_unconfined = true`, and the supervisor warns at start and at each worker's start.
  `wasmkernel-server worker --probe WHAT --uid N --config C`, run as uid 0, drops to uid N,
  confines as a worker, tries one thing (`read PATH`, `write PATH`, `connect HOST:PORT`,
  `ptrace`, `unshare`, `clone-newuser`, `clone3`, `cache`, `maps`, `resolve NAME`,
  `socket KIND`, `socketpair KIND`, `addresses`) and prints `ok` or `errno <n>` (the addresses
  after `ok` for `resolve`, their count for `addresses`). `builder --probe WHAT --uid N
  --config C --out DIR` confines as a builder of `DIR` instead.
- **Names over HTTPS.** A confined worker may reach no DNS server, so with `[sandboxes] doh` its
  sandboxes' names (and a builder's) are looked up by DNS over HTTPS (RFC 8484): each query
  goes to the URLs in order until one answers, 5 s each, through the server's TLS stack with
  the web's root certificates compiled in. NXDOMAIN, or an answer with no A record, is the
  sandbox's NXDOMAIN; any other failure of every URL is its SERVFAIL. Each URL must be `https`
  to an IPv4 address on port 443, as the confinement allows no other port and no name can be
  looked up before the resolver is reached. Without `doh` the host's resolver answers, as
  outside a pod.
- **Cgroups, when the pod delegates them.** When the supervisor can write its own cgroup (v2), it
  moves itself into `<own>/supervisor/` and starts each worker in `<own>/workers/<uid>/`, with
  `memory.max` = the plan's `max_memory_mib` x `max_live` + 512 MiB and `cpu.max` = the plan's
  `max_cpus` x `max_live` cores. The plan is that of the call that starts the worker; a plan that
  the pod's `[plans]` does not hold gets the server's caps. Otherwise the supervisor logs once
  that the plan caps and the pod's limits bound the workers.
- With `[auth.tokens]`, `keys = true` and `[[accounts]]`, the server warns at start that the
  accounts' keys work beside the tokens.

## Kubernetes

The repository's [`deploy/`](../../deploy/README.md) holds what runs the two processes as two pods:
a multi-arch image with the pinned kernel set, example manifests (the router's Deployment, the
sandboxes StatefulSet, their NetworkPolicies and PVCs), and an acceptance run on a kind cluster,
from two accounts in two workers to the network wall. The sandboxes pod needs only the `SETUID`
and `SETGID` capabilities, with `hostUsers: false` where the cluster supports it.

## Calling it

Every call carries `Authorization: Bearer <key or token>` (see Auth modes above). A call that
changes state (POST, PUT, DELETE) should carry an `Idempotency-Key`: the service keeps the answer
to each key for 24 hours, a repeat of the same request gets that answer and never runs twice, a
repeat of a request still running waits for it, and the same key on another request is `422
idempotency-key-reused`. Without the header a call just runs. `500` and `503` answers are not
kept, so a retry can fix them.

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
| `POST /v1/sandboxes/{name}/http` | `{port?, method?, path, headers?: [[k, v]], body? or body_b64?, timeout_ms?}` | `{status, headers: [[k, v]], body or body_b64, truncated}` |
| `PUT /v1/sandboxes/{name}/archive?path=[&as_root=true]` | raw tar | `{"files": n, "bytes": n}` |
| `GET /v1/sandboxes/{name}/archive?path=` | | tar (`application/x-tar`), `X-Entries: n` |
| `DELETE /v1/admin/environments/{id}[?account=]` | | `{"deleted": n}` |
| `DELETE /v1/sandboxes/{name}` | | 204 |
| `GET /v1/account` | | `{id, plan: {caps}, use: {live, kept, kept_bytes, cpus, memory_mib, disk_mib}}` |

A create answers the sandbox with `hosts` and `hosts_cut` added. A sandbox is `{name, template,
cpus, memory_mib, disk_mib, idle_minutes, keep, state, created_at, expires_at}`. Times are Unix
seconds; `expires_at` is `null` for a kept sandbox. `exit.kind` is `status`, `signal`, `timed_out`
or `interrupted`; `code` is the status or signal number, else `null`.

Errors are `{"error": {"kind", "message"}}`:

| Status | Kinds |
|---|---|
| 400 | `over-cap`, `out-of-range`, `unknown-template`, `bad-name`, `file-error`, `bad-archive` |
| 401 | `unauthorized` |
| 404 | `not-found` (also another account's or environment's sandbox) |
| 409 | `name-taken`, `busy` |
| 413 | `over-cap` (a request body over its limit) |
| 422 | `idempotency-key-reused` |
| 429 | `quota` |
| 500 | `internal` (the detail goes to the server's stderr only) |
| 502 | `nothing-listens`, `bad-response` |
| 503 | `server-full` |
| 504 | `timeout` |

Request bodies may be up to about 22 MiB: a file or stdin of the library's 16 MiB cap, as base64
for stdin. A body over its limit is `413 over-cap`; the archive push has its own limit, 320 MiB.

## http: call a server in a sandbox

`POST /v1/sandboxes/{name}/http` makes one HTTP/1.1 request to a program that listens on a port of
the sandbox's `127.0.0.1`, and answers what it said. No host port is opened.

- Defaults: port 8080, method `GET`, timeout 30 s, cut to the plan's `max_time_limit_secs`. An
  asked `timeout_ms` over the plan's limit is `400 over-cap`. The deadline counts the lookup and
  the restore of a suspended or kept sandbox too. A connect is capped by kwtty at about 10 s, so a
  longer timeout still fails at about 10 s.
- `502 nothing-listens` ("nothing listens on port N in sandbox NAME"), `504 timeout`, and `502
  bad-response` when the answer is not HTTP/1.x or breaks a bound. A bad method, path or header is
  `400 bad-name`. The caller cannot set `Host`, `Content-Length`, `Transfer-Encoding` or
  `Connection`.
- The answer's body is cut at 8 MiB (`truncated: true`). A body that is not UTF-8, also one cut
  in the middle of a code point, comes back as `body_b64`, not `body`.
- A program that answers early and never reads the rest of a large request body gets `timeout`,
  not its answer.
- A keyed call that got 502 or 504 replays that answer for the key's life (only 500 and 503 are
  not kept). A client that waits for a server to come up must not reuse a key.
- A recipe that starts a server in the sandbox must wait for the port: retry while nothing
  listens, for a bounded time, not a fixed sleep. Python's `http.server` listens 2.3 to 3.8 s
  after its start command returns.

## Archives: copy a folder

`PUT /v1/sandboxes/{name}/archive?path=P[&as_root=true]` unpacks a raw tar body at `P` and answers
`{"files", "bytes"}`. `GET ...?path=P` answers a tar of `P` (`application/x-tar`, with `X-Entries`);
a folder gives its contents, a file gives the file.

- Caps: 256 MiB of file bytes and 20,000 entries; over is `400 over-cap` and names the cap. The
  PUT body limit is 320 MiB (`413 over-cap`). A bad archive is `400 bad-archive`; a pull path that
  is missing is `404` naming it.
- Files are made 0644 and folders 0755. A push unpacks as `user`, or as root with `as_root`.
- A relative path starts at `/home/user` for both. `run` runs as root in `/root` unless `as_user`
  is set, so use absolute paths, or `as_user`.
- A push needs disk room for the tar's parts (in `/var/tmp`) and the unpacked files.
- Pull of a symlink: a link to a folder gives the folder's contents; a link to a file gives the
  link itself.
- The link check covers one archive. Links already in the sandbox (from an earlier push or a
  `run`) are followed by a later push, and with `as_root` such a link can lead outside the target.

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
`{"at", "event", "account", "environment", "host", "name", "cpus", "memory_mib", "disk_mib",
"duration_ms"?, "kept_bytes"?}`, `at` in Unix seconds; `environment` is `default` in key mode and
`host` is `local`, where the sandbox runs. The events are `create`, `delete`, `keep`, `run` (with
its duration) and a `sample` of each live sandbox every minute (with a kept one's bytes).

A `registry.json` that does not parse is left as it is, with a copy beside it
(`registry.json.bad-<unix seconds>`): until it is fixed, the service finds no sandbox and makes
none.
