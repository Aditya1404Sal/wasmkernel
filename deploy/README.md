<!--
SPDX-License-Identifier: MIT
Copyright (C) 2026 unkernel contributors
-->

# Deploying the sandbox server on Kubernetes

This folder holds a multi-arch image and example manifests for the sandbox server in its
two-pod form. They are an example: Golem's operators adapt them.

- `Dockerfile` builds `wasmkernel-server` and puts the pinned kernel set at
  `/opt/wasmkernel/kernels/d972500-d7.1-wkcpu.2-vdso.2-fence.1/`. The entry point is
  `wasmkernel-server`, so a pod runs `router --config ...` or `sandboxes --config ...`.
- `fetch-kernels.sh DIR` fetches the pinned kernel set into `DIR` and checks it against
  `kernel/SHA256SUMS.R`; any mismatch fails.
- `k8s/` holds the manifests, in the namespace `wasmkernel-compute`.

Build, from the repository root:

```sh
docker buildx build --platform linux/arm64,linux/amd64 -f deploy/Dockerfile -t wasmkernel-server:dev .
```

Add `--load` for a local image (a multi-platform image needs the containerd image store;
without it, build one platform at a time).

## What is in `k8s/`

- `router`: a Deployment with one replica (`strategy: Recreate`, because its volume is
  ReadWriteOnce), a 10 Gi PVC and the Service `router` on 7878 (HTTPS). It is the only part that
  talks to Golem.
- `sandboxes`: a StatefulSet with one replica and a headless Service on 7879. A volume claim
  template of 100 Gi holds the state. The pod runs as root with only `SETUID` and `SETGID`,
  `allowPrivilegeEscalation: false`, a read-only root file system and `hostUsers: false`. The
  supervisor starts one confined worker per account, each as its own uid. Its requests and
  limits are `[server]`'s totals in `config.yaml` plus 2 CPUs and 4 GiB for the supervisor, a
  base build and the workers' own memory: change them together.
- NetworkPolicy `sandboxes`: ingress from the router pod on 7879 only; egress to the internet on
  TCP 80 and 443 only, with the private, shared, link-local, loopback, benchmarking, reserved
  and NAT64 ranges left out. There is no DNS rule: names are looked up over HTTPS (see below).
- NetworkPolicy `router`: ingress on 7878; egress to the sandboxes pod on 7879 and to kube-dns.
- ConfigMap `wasmkernel-config`: one config for both modes.

Create the namespace, then the objects that hold keys (they are not in `k8s/`), then the rest:

```sh
kubectl apply -f deploy/k8s/namespace.yaml
kubectl -n wasmkernel-compute create secret generic internal-secret --from-literal=secret="$(head -c 32 /dev/urandom | base64)"
kubectl -n wasmkernel-compute create secret tls router-tls --cert=tls.crt --key=tls.key
kubectl -n wasmkernel-compute create configmap jwks --from-file=jwks.json
kubectl apply -k deploy/k8s
```

- `jwks.json` is Golem's JWKS. For a test without Golem, `wasmkernel-server test-signer init
  --dir D` writes one, `D/jwks.json`, and its key signs tokens (`test-signer token --dir D`).
- The router's certificate names `router.wasmkernel-compute.svc`, the Service's name.
- `config.yaml`'s `[router.sandboxes]` URL holds the namespace and the cluster domain
  (`cluster.local`): change it with either.

## What operators adapt

- The image name: `wasmkernel-server:dev` in `router.yaml` and `sandboxes.yaml`.
- The storage class of the sandboxes volume. Use XFS (with reflinks) or Btrfs: a sandbox's disk
  is a copy-on-write clone of the base disk there, and a sparse copy elsewhere, which is slower
  and takes more space.
- The plan table, `[plans.*]` in `config.yaml`, and the server totals `[server]`.
  `max_disk_mib` stays under the sandboxes volume.
- The JWKS: the example reads `jwks_file` from the ConfigMap `jwks`. With `jwks_url`, the router
  policy needs an `ipBlock` rule on 443 (or your CNI's FQDN rule) for Golem's JWKS host, because
  a NetworkPolicy peer is never a host name.
- TLS: the router serves HTTPS from the Secret `router-tls`, and the config's issuer and audience
  must match Golem's tokens. The hop from the router to the sandboxes pod is plain HTTP: the
  shared internal secret authenticates it and crosses the pod network in clear text. Where that
  network is not trusted, carry the hop over mTLS with a service mesh; the config refuses an
  `https://` sandbox host, as the sandboxes listener serves no TLS.
- The uid range: `first_uid = 10000` and `uid_count = 50000` fit the 65,536 ids of a pod with
  `hostUsers: false`. With `confine = true` the supervisor reads `/proc/self/uid_map` at start and
  refuses a range that is not mapped. A larger range needs the kubelet's `idsPerPod`; with
  `hostUsers` on, pick a range that no other workload on the node uses. Uids are not given back
  yet: each account that ever used the pod keeps its uid, so the default range serves about
  50,000 distinct accounts over the pod's life, and after that a new account's calls answer
  `503 server-full`.
- The DoH resolvers, `doh` in `[sandboxes]`: each is an IPv4 literal on port 443 whose TLS
  certificate names that address. A resolver on the internet needs no policy change; one inside
  a private range needs its own `ipBlock` on 443 in the sandboxes policy.
- Node needs: Linux 6.8 or later (landlock ABI 4), x86_64 or arm64, and a CNI that enforces
  NetworkPolicy egress. A cgroup of its own is used only when the cluster delegates one. The
  runtime's default seccomp profile (`RuntimeDefault`) must allow the three landlock calls,
  `landlock_create_ruleset`, `landlock_add_rule` and `landlock_restrict_self`; without them the
  supervisor refuses to start, and its message names the errno.
- No mount over a file in the node's `/sys`. The runtime mounts a fresh sysfs for a
  `hostUsers: false` pod, and the kernel refuses it in a user namespace while part of the
  node's sysfs is hidden: the pod sandbox then fails with "error mounting "sysfs" ... operation
  not permitted". A kind node on a host with DMI has such mounts (see Acceptance).
- Any public address of the cluster itself that serves internal-only routes on 80 or 443 must
  go into the sandboxes policy's `except` list, as the policy allows 80 and 443 to every public
  address and can name a peer outside the cluster only by its address: a Kubernetes API
  endpoint on a public address, a hostNetwork ingress on the nodes' public addresses, an internal
  admin route on a public load balancer. `acceptance/run.sh` tries the API endpoint's own
  address in item 8, so on such a cluster item 8 fails until that address is out; it cannot find
  the others, so name them in `WALL_EXTRA` (see Acceptance) for item 8 to try.
- Spec 12 item 7: what the sandboxes pod asks of the cluster. It is the two capabilities `SETUID`
  and `SETGID`, `hostUsers: false` where the cluster supports it, and no other privilege. The
  operators decide whether their cluster grants these.
- Probes: each pod has a TCP readiness probe on its port (7878, 7879), so a rollout waits for
  the sandboxes supervisor to compile the kernel cache and listen. There is no liveness probe: a
  TCP check cannot see a hung supervisor that still accepts, and a restart ends every account's
  live sandboxes. The kubelet probes from the node, and whether the sandboxes policy, which takes
  calls from the router only, lets that through is the CNI's choice (kindnet does); where it
  does not, add an ingress rule for the nodes' addresses on 7879. Tune the probes as you need.
- Pod Security: the namespace needs the `baseline` level. `restricted` refuses the sandboxes pod
  for its `SETUID` and `SETGID`; the router pod passes `restricted`.
- `hostUsers: false` with a volume needs idmapped mounts in the runtime and the volume's file
  system: checked on Btrfs; XFS and ext4 support them; NFS does not.
- The router's volume must be writable by uid 10001. `fsGroup: 10001` does that where the
  storage applies it; storage that ignores it (kind's local-path does) needs a folder that uid
  10001 can write (local-path makes it 0777).

## Things to know

- A registry entry whose host is not in `[router.sandboxes]` (for example `local`, after a move
  from one-process mode) answers 500. Move or delete such entries.
- A router restart or rollout leaves the sandboxes pod's sandboxes running. At SIGTERM the
  router takes no new connection and waits for the calls in flight:
  `terminationGracePeriodSeconds: 1830` covers the longest call of the default plans (a `run` of
  1800 s and the router's 30 s margin). A call that the router's end cuts (a crash, a kill, a call
  past the grace) goes on in its worker, and its answer is lost. Its retry under the same
  `Idempotency-Key` answers the stored `409 busy` "the router restarted during this call; it may
  have run" and runs nothing; a call without a key has no stored answer, so its retry runs it
  again. With one replica and `Recreate`, a rollout has no router until the old one ends: a
  shorter grace makes rollouts shorter, and the calls it cuts answer that 409.
- When the sandboxes pod stops, the supervisor sends SIGTERM on to each worker and builder, and
  each worker saves its running kept sandboxes and exits. The supervisor waits for the calls in
  flight to end, then up to 100 s for the workers, and kills those left;
  `terminationGracePeriodSeconds: 120` bounds the whole stop.
- Both pods run with a read-only root file system. A run of the image under the same limits
  (no capability but SETUID and SETGID, no new privileges) wrote only to the state volume, so
  no `emptyDir` is mounted.
- The supervisor ends a worker after 10 minutes with no live sandbox and no call
  (`worker_idle_secs`).

## Acceptance on a test cluster

`acceptance/` checks the two-pod form on a one-node kind cluster, from two accounts in two
workers to the network wall (the items are in `acceptance/run.sh`). The cluster's kubeconfig
goes to a file of its own, so `~/.kube/config` and its current context stay as they are:

```sh
export KUBECONFIG="$HOME/wk-accept.kubeconfig"
kind create cluster --name wk-accept --config deploy/acceptance/kind.yaml --kubeconfig "$KUBECONFIG"
# On a host with DMI (x86_64 VMs) kind binds its own files over /sys/class/dmi/id/product_*,
# and then the kernel refuses the sysfs of a hostUsers: false pod: take those mounts away.
docker exec wk-accept-control-plane sh -c \
  'findmnt -rn -o TARGET -R /sys | while read -r t; do [ ! -f "$t" ] || umount "$t"; done'
kind load docker-image wasmkernel-server:dev --name wk-accept
# A private address outside the cluster, for the network wall.
docker run -d --name wk-accept-lan --network kind \
  busybox:1.37.0@sha256:5b0da975d434fb4475a57a353c505122dffbe8b066b7414a3a4391e20bc41028 \
  sh -c 'echo ok > /tmp/index.html && exec httpd -f -p 80 -h /tmp'
sh deploy/acceptance/run.sh --context kind-wk-accept init
kubectl --context kind-wk-accept apply -f deploy/k8s/namespace.yaml
kubectl --context kind-wk-accept apply -k deploy/acceptance
gw=$(docker network inspect kind -f '{{range .IPAM.Config}}{{.Gateway}} {{end}}' | tr ' ' '\n' | grep -m1 '\.')
lan=$(docker inspect wk-accept-lan -f '{{range .NetworkSettings.Networks}}{{.IPAddress}}{{end}}')
WALL_EXTRA="$gw:80 $lan:80" sh deploy/acceptance/run.sh --context kind-wk-accept
```

The overlay sizes the example for one machine and adds a plan with an open network for the
network wall. `run.sh init` makes the test signer, the internal secret and the router's TLS pair
in `acceptance/.signer/`, which git ignores, and makes the pair again when it ends within a day
(apply again then). `WALL_EXTRA` adds to item 8 the targets that `run.sh` cannot find from the
cluster: here the node's gateway (the kind network's) and a container beside the node. `run.sh`
prints PASS or FAIL per item; its header lists what it needs and the variables it reads. The CI
job `kind` (`.github/workflows/ci.yml`, run by hand) runs these steps on x86_64.
