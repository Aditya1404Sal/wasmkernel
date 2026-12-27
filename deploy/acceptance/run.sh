#!/bin/sh
# SPDX-License-Identifier: MIT
# Copyright (C) 2026 unkernel contributors
#
# The acceptance of the two-pod form, against a cluster that runs deploy/acceptance: 1 two
# accounts in two workers, 2 a server that answers again after keep and a restart, 3 archives,
# 4 tokens and environments, 5 the admin delete, 6 the shared files and a new account's first
# create, 7 egress by the token's hosts, 8 the network wall. It prints PASS or FAIL per item
# and exits 1 if one failed.
#
#   sh deploy/acceptance/run.sh --context C init      make .signer/, once, before the apply
#   kubectl --context C apply -k deploy/acceptance
#   sh deploy/acceptance/run.sh --context C [ITEM...]  items 1 to 8 (default: all, in order)
#   sh deploy/acceptance/run.sh --context C fork      time a fork on the sandboxes volume
#
# kubectl reads KUBECONFIG; the context is required, so the current one is never used. Needs
# kubectl, curl, jq, tar, openssl (init) and Docker, which runs IMAGE's test-signer (default
# wasmkernel-server:dev) unless WK_SERVER names a wasmkernel-server binary. WK_TIMED goes before
# the timed parts (item 6's creates, fork), such as a lock command ending in --. WALL_EXTRA adds
# item 8 targets outside the cluster, HOST:PORT each, which the control pod must reach: on kind,
# the kind network's gateway and a container on that network (deploy/README.md). OUT keeps the
# calls and answers, and the timed parts' stderr (default: a temporary folder, removed at the
# end). config.toml must be deploy/k8s/config.yaml's config but for [server], [plans.open] and
# warm_profiles: run.sh checks that first.
set -u
here=$(cd "$(dirname "$0")" && pwd)
NS=wasmkernel-compute
HOST=router.$NS.svc
CFG=/etc/wasmkernel/config/config.toml
STATE=/var/lib/wasmkernel
IMAGE=${IMAGE:-wasmkernel-server:dev}
SIGNER=$here/.signer
CONTEXT=

usage() { sed -n '5,24p' "$0" >&2; exit 2; }
while [ $# -gt 0 ]; do
    case $1 in
        --context) [ $# -ge 2 ] || usage; CONTEXT=$2; shift 2 ;;
        --context=*) CONTEXT=${1#--context=}; shift ;;
        -h | --help) usage ;;
        *) break ;;
    esac
done
[ -n "$CONTEXT" ] || usage

k() { kubectl --context "$CONTEXT" "$@"; }
kn() { k -n "$NS" "$@"; }
pod() { kn exec sandboxes-0 -c sandboxes -- "$@"; }
say() { printf '%s %s\n' "$(date '+%H:%M:%S')" "$*"; }

# signer DIR COMMAND [FLAG...]: the test signer of DIR.
signer() {
    _d=$1
    shift
    if [ -n "${WK_SERVER:-}" ]; then
        "$WK_SERVER" test-signer "$@" --dir "$_d"
    else
        docker run --rm --user "$(id -u):$(id -g)" -v "$SIGNER:$SIGNER" "$IMAGE" \
            test-signer "$@" --dir "$_d"
    fi
}

if [ "${1:-}" = init ]; then
    umask 077
    mkdir -p "$SIGNER"
    [ -f "$SIGNER/signer.pk8" ] || signer "$SIGNER" init || exit 1
    # A second signer, whose key id the JWKS does not hold (item 4).
    [ -f "$SIGNER/other/signer.pk8" ] || signer "$SIGNER/other" init || exit 1
    [ -f "$SIGNER/internal-secret" ] ||
        head -c 32 /dev/urandom | base64 | tr -d '\n' > "$SIGNER/internal-secret"
    # A pair lasts 30 days: one that ends within a day is made again, and needs a new apply.
    tls="kept"
    if [ ! -f "$SIGNER/tls.crt" ] ||
        ! openssl x509 -checkend 86400 -noout -in "$SIGNER/tls.crt" > /dev/null 2>&1; then
        printf '[req]\ndistinguished_name = dn\nx509_extensions = ext\nprompt = no\n[dn]\nCN = %s\n[ext]\nsubjectAltName = DNS:%s\n' \
            "$HOST" "$HOST" > "$SIGNER/req.cnf"
        openssl req -x509 -newkey rsa:2048 -nodes -days 30 -config "$SIGNER/req.cnf" \
            -keyout "$SIGNER/tls.key" -out "$SIGNER/tls.crt" 2> /dev/null || exit 1
        tls="new: apply again"
    fi
    chmod 0644 "$SIGNER/jwks.json"
    echo "made $SIGNER: the signer, a second signer, the internal secret, the router's TLS pair ($tls)"
    exit 0
fi

# The lines of a config without its comments, blank lines and the parts the acceptance changes.
config_lines() {
    awk '/^[ \t]*#/ || /^[ \t]*$/ {next}
        /^\[/ {skip = ($0 == "[server]" || $0 == "[plans.open]")}
        skip || /^warm_profiles[ \t]*=/ {next}
        {print}'
}
example=$(sed -n '/^  config.toml: |$/,$p' "$here/../k8s/config.yaml" | sed '1d; s/^    //' |
    config_lines)
if [ -z "$example" ] || [ "$example" != "$(config_lines < "$here/config.toml")" ]; then
    echo "run.sh: config.toml differs from deploy/k8s/config.yaml beyond [server], [plans.open] and warm_profiles:" >&2
    _t=$(mktemp -d)
    printf '%s\n' "$example" > "$_t/deploy-k8s"
    config_lines < "$here/config.toml" > "$_t/acceptance"
    (cd "$_t" && diff deploy-k8s acceptance) >&2
    rm -rf "$_t"
    exit 1
fi
for f in signer.pk8 other/signer.pk8 jwks.json tls.crt; do
    [ -f "$SIGNER/$f" ] || { echo "run.sh: no $SIGNER/$f: run init, then apply" >&2; exit 2; }
done

# A named OUT stays; a temporary one is made below, for a run, and goes at its end.
OUT_KEEP=${OUT:+1}
OUT=${OUT:-}
RUN=${WK_RUN:-$(date +%s)}
A=acc-a-$RUN
B=acc-b-$RUN
passed=0
failed=0
n=0
FWD=
WALL=
PORT=${WK_PORT:-}
UA=- UE=- UF=

# tok ACCOUNT ENV [FLAG VALUE...]: a token of the test signer, made at most 200 s ago.
tok() {
    _f=$OUT/tokens/$(printf '%s_' "$@" | tr -c 'A-Za-z0-9_.-' '_')
    if [ -f "$_f" ] && [ $(($(date +%s) - $(head -1 "$_f"))) -lt 200 ]; then
        sed -n 2p "$_f"
        return
    fi
    _a=$1 _e=$2
    shift 2
    _t=$(signer "$SIGNER" token --account "$_a" --environment "$_e" "$@") || return 1
    printf '%s\n%s\n' "$(date +%s)" "$_t" > "$_f"
    echo "$_t"
}

# use ACCOUNT ENV [FLAG VALUE...]: the account, environment and token flags of the calls below.
use() {
    UA=$1 UE=$2
    shift 2
    UF="$*"
}
# shellcheck disable=SC2086 # UF is flag words
T() { tok "$UA" "$UE" $UF; }

# api METHOD PATH TOKEN [CURL-ARG...]: the router's answer, $code and the file $body.
api() {
    _m=$1 _p=$2 _t=$3
    shift 3
    n=$((n + 1))
    body=$OUT/calls/$n
    code=$(curl -sS -o "$body" -w '%{http_code}' --max-time "${MAXT:-900}" \
        --cacert "$SIGNER/tls.crt" --resolve "$HOST:$PORT:127.0.0.1" \
        -X "$_m" -H "Authorization: Bearer $_t" "$@" "https://$HOST:$PORT$_p" 2> "$body.err") ||
        code=000
    echo "$n $UA/$UE $_m $_p -> $code $(head -c 400 "$body" | tr '\n' ' ')" >> "$OUT/calls.log"
}
json() { jq -r "$@" < "$body" 2> /dev/null; }
send() { api "$1" "$2" "$(T)" -H 'Content-Type: application/json' --data-binary "$3"; }

# create NAME [JSON]: a minimal sandbox, unless JSON says otherwise; noted for the cleanup.
create() {
    _x=${2:-}
    [ -n "$_x" ] || _x='{}'
    send POST /v1/sandboxes "$(jq -cn --arg n "$1" --argjson x "$_x" \
        '{name: $n, template: "minimal"} + $x')"
    [ "$code" = 201 ] && echo "$UA $UE $1" >> "$OUT/made"
}
# run NAME SCRIPT [JSON]: also $rc (the exit code), $out and $err.
run() {
    _x=${3:-}
    [ -n "$_x" ] || _x='{}'
    send POST "/v1/sandboxes/$1/run" "$(jq -cn --arg s "$2" --argjson x "$_x" \
        '{script: $s, timeout_ms: 120000} + $x')"
    rc=$(json '.exit.code // "none"')
    out=$(json '.stdout_b64 // "" | @base64d')
    err=$(json '.stderr_b64 // "" | @base64d')
}
del() { api DELETE "/v1/sandboxes/$1" "$(T)"; }

# check DETAIL CONDITION: one check of the item, CONDITION a shell test; a failed one fails it.
check() {
    if eval "$2"; then
        say "     ok: $1"
    else
        say "     NOT: $1"
        bad=1
    fi
}
result() {
    if [ "$bad" = 0 ]; then
        passed=$((passed + 1))
        say "PASS $1: $2"
    else
        failed=$((failed + 1))
        say "FAIL $1: $2"
    fi
}

# A forward to the router's Service on a free local port; again after a router restart.
forward() {
    if [ -n "$FWD" ]; then
        kill "$FWD" 2> /dev/null
        wait "$FWD" 2> /dev/null
    fi
    # A plain command, not a function: $! is then kubectl's own pid, which kill ends.
    kubectl --context "$CONTEXT" -n "$NS" port-forward svc/router 0:7878 > "$OUT/forward.log" 2>&1 &
    FWD=$!
    PORT=
    _fi=0
    while [ $_fi -lt 150 ] && [ -z "$PORT" ] && kill -0 "$FWD" 2> /dev/null; do
        sleep 0.2
        PORT=$(sed -n 's/^Forwarding from 127\.0\.0\.1:\([0-9]*\) .*/\1/p' "$OUT/forward.log")
        _fi=$((_fi + 1))
    done
    [ -n "$PORT" ] || { say "no forward to the router: $(cat "$OUT/forward.log")"; return 1; }
}
# Waits until the router answers; a forward that ended is made again.
ready() {
    _ri=0
    while [ $_ri -lt 150 ]; do
        kill -0 "$FWD" 2> /dev/null || forward || true
        api GET /v1/account "$(tok "$A" ready)"
        [ "$code" = 200 ] && return 0
        sleep 2
        _ri=$((_ri + 1))
    done
    say "the router does not answer: $code $(head -c 300 "$body")"
    return 1
}
# Waits until the sandboxes pod's supervisor listens: it compiles the kernel cache first.
listening() {
    _li=0
    while [ $_li -lt 300 ]; do
        kn logs sandboxes-0 -c sandboxes 2> /dev/null | grep -q ' for a router, ' && return 0
        sleep 2
        _li=$((_li + 1))
    done
    say "the sandboxes pod does not listen: $(kn logs sandboxes-0 -c sandboxes --tail=3 2>&1)"
    return 1
}
# wait_pod LABEL: until the one pod of LABEL is ready and not being deleted.
wait_pod() {
    _wi=0
    while [ $_wi -lt 150 ]; do
        _s=$(kn get pod -l "$1" -o jsonpath='{range .items[*]}{.metadata.deletionTimestamp}|{.status.conditions[?(@.type=="Ready")].status}{"\n"}{end}')
        [ "$_s" = "|True" ] && return 0
        sleep 2
        _wi=$((_wi + 1))
    done
    return 1
}
# Stops the router's pod and the sandboxes pod (at SIGTERM the workers save their kept
# sandboxes), then waits for the new pods, the router's answer and the supervisor's listen.
restart() {
    kn delete pod -l app=router --wait=true > /dev/null &&
        kn delete pod sandboxes-0 --wait=true > /dev/null &&
        wait_pod app=router && wait_pod app=sandboxes && forward && ready && listening
}

# "pid uid account" of each worker process in the sandboxes pod.
workers() {
    pod bash -c 'for d in /proc/[0-9]*; do
        c=$(tr "\0" " " < "$d/cmdline" 2> /dev/null) || continue
        case $c in *" worker --config "*) ;; *) continue ;; esac
        set -- $c
        a=
        while [ $# -gt 1 ]; do [ "$1" = --account ] && a=$2; shift; done
        echo "${d#/proc/} $(awk "/^Uid:/ {print \$2}" "$d/status") $a"
    done'
}
worker_of() { workers | awk -v a="$1" '$3 == a {print $1, $2}'; }
# probe UID WHAT [ARG]: a process confined as a worker of UID tries WHAT; its answer's line.
probe() {
    _u=$1
    shift
    pod wasmkernel-server worker --probe "$@" --uid "$_u" --config "$CFG" 2>&1 | tail -1
}
# as UID COMMAND: a shell command in the sandboxes pod as UID, not confined.
as() { pod setpriv --reuid="$1" --regid="$1" --clear-groups bash -c "$2"; }
# The last uid of the range, which no account gets before the range is full.
last_uid() {
    pod cat "$CFG" | awk -F= '
        $1 ~ /^\[/ {s = $1 ~ /^\[sandboxes\]/}
        s && $1 ~ /^ *first_uid *$/ {f = $2 + 0}
        s && $1 ~ /^ *uid_count *$/ {c = $2 + 0}
        END {print (f ? f : 10000) + (c ? c : 50000) - 1}'
}

i1() {
    use "$A" e1
    create one
    c1=$code
    use "$B" e1
    create two
    check "a sandbox of each account: $c1 $code" '[ "$c1$code" = 201201 ]'
    use "$A" e1
    run one 'echo one'
    r1=$rc
    use "$B" e1
    run two 'echo two'
    check "each runs: $r1 $rc" '[ "$r1$rc" = 00 ]'
    wa=$(worker_of "$A")
    wb=$(worker_of "$B")
    pa=${wa% *} ua=${wa#* } pb=${wb% *} ub=${wb#* }
    check "two worker processes with two uids: $A pid $pa uid $ua, $B pid $pb uid $ub" \
        '[ -n "$pa" ] && [ -n "$pb" ] && [ "$pa" != "$pb" ] && [ "$ua" != "$ub" ]'
    file=$STATE/workers/$ua/i1-file
    own=$(probe "$ua" read "$STATE/workers/$ua")
    put=$(probe "$ua" write "$file")
    ab=$(probe "$ub" read "$STATE/workers/$ua")
    abf=$(probe "$ub" read "$file")
    ba=$(probe "$ua" read "$STATE/workers/$ub")
    as "$ua" "rm -f $file"
    check "as worker uids: $ua reads its own folder ($own) and writes a file in it ($put); $ub reads $ua's folder ($ab) and that file ($abf); $ua reads $ub's folder ($ba)" \
        '[ "$own" = ok ] && [ "$put" = ok ] && [ "$ab" = "errno 13" ] && [ "$abf" = "errno 13" ] && [ "$ba" = "errno 13" ]'
    as "$ua" "kill -KILL $pa"
    _ki=0
    while [ $_ki -lt 50 ] && pod test -d "/proc/$pa" 2> /dev/null; do
        sleep 0.2
        _ki=$((_ki + 1))
    done
    check "$A's worker $pa is gone after SIGKILL" 'pod test ! -d "/proc/$pa" 2> /dev/null'
    run two 'echo still'
    wb2=$(worker_of "$B")
    check "$B's sandbox still runs ($rc, $out) in the same worker (${wb2% *})" \
        '[ "$rc" = 0 ] && [ "$out" = still ] && [ "${wb2% *}" = "$pb" ]'
    del two
    use "$A" e1
    api GET /v1/sandboxes/one "$(T)"
    say "     $A's temporary sandbox after its worker's end: $code $(json '.state // .error.kind')"
    del one
    result 1 "two accounts' sandboxes in two workers (pids $pa, $pb; uids $ua, $ub); killing $A's left $B's running; neither reads the other's folder or a file in it"
}

i2() {
    use "$A" web
    create web '{"template": "python"}'
    check "a python sandbox: $code" '[ "$code" = 201 ]'
    run web 'setsid python3 -m http.server 8080 > /tmp/http.log 2>&1 < /dev/null &'
    check "python3 -m http.server 8080 starts detached: $rc" '[ "$rc" = 0 ]'
    get() {
        _gi=0
        while [ $_gi -lt "$1" ]; do
            send POST /v1/sandboxes/web/http '{"path": "/"}'
            [ "$code" = 200 ] && [ "$(json .status)" = 200 ] && return 0
            sleep 1
            _gi=$((_gi + 1))
        done
        return 1
    }
    get 60
    first=$code/$(json .status)
    check "http GET / answers $first with a directory listing" \
        '[ "$first" = 200/200 ] && grep -q "Directory listing" "$body"'
    send POST /v1/sandboxes/web/keep '{}'
    check "keep: $code $(json -c .)" '[ "$code" = 200 ] && [ "$(json .kept)" = true ]'
    say "     restarting the router's pod and the sandboxes pod"
    check "both pods restarted and the router answers" restart
    get 120
    again=$code/$(json .status)
    check "http GET / answers $again with a directory listing" \
        '[ "$again" = 200/200 ] && grep -q "Directory listing" "$body"'
    send POST /v1/sandboxes/web/http '{"port": 8081, "path": "/"}'
    msg=$(json .error.message)
    check "port 8081: $code $(json .error.kind): $msg" \
        '[ "$code" = 502 ] && [ "$msg" = "nothing listens on port 8081 in sandbox web" ]'
    del web
    result 2 "a detached python3 -m http.server: GET / $first; kept; both pods restarted; GET / $again; port 8081: $msg"
}

i3() {
    use "$A" files
    create build
    check "a sandbox: $code" '[ "$code" = 201 ]'
    d=$OUT/i3
    rm -rf "$d"
    mkdir -p "$d/proj/src" "$d/want" "$d/got" "$d/many" "$d/dots/a" "$d/link"
    i=0
    while [ $i -lt 500 ]; do
        f=f$(printf %03d $i).txt
        printf 'source %d\n' $i > "$d/proj/src/$f"
        printf 'source %d\n-built' $i > "$d/want/$f"
        i=$((i + 1))
    done
    # shellcheck disable=SC2016 # build.sh's own text
    printf '%s\n' 'mkdir -p out' \
        'for f in src/*; do { cat "$f"; printf %s -built; } > "out/${f#src/}"; done' \
        > "$d/proj/build.sh"
    tarc() { COPYFILE_DISABLE=1 tar --format ustar "$@"; }
    put() { api PUT "/v1/sandboxes/build/archive?path=$1" "$(T)" \
        -H 'Content-Type: application/x-tar' --data-binary "@$2"; }
    tarc -cf "$d/proj.tar" -C "$d/proj" .
    put proj "$d/proj.tar"
    check "push of src/ (500 files) and build.sh: $code $(json -c .)" '[ "$code" = 200 ]'
    run build 'cd proj && sh build.sh' '{"as_user": true}'
    check "the build in the sandbox: $rc" '[ "$rc" = 0 ]'
    api GET "/v1/sandboxes/build/archive?path=proj/out" "$(T)"
    cp "$body" "$d/out.tar"
    tar -xf "$d/out.tar" -C "$d/got"
    got=$(find "$d/got" -type f | wc -l | tr -d ' ')
    check "pull of out/: $code, $got files, each the build's" \
        '[ "$code" = 200 ] && [ "$got" = 500 ] && diff -r "$d/want" "$d/got" > "$d/diff"'
    (cd "$d/many" && i=0 && while [ $i -le 20000 ]; do : > f$i && i=$((i + 1)); done)
    tarc -cf "$d/many.tar" -C "$d/many" .
    put many "$d/many.tar"
    cap=$(json .error.message)
    check "20,001 entries: $code $(json .error.kind): $cap" \
        '[ "$code" = 400 ] && [ "$(json .error.kind)" = over-cap ] && [ "$cap" = "the archive has over 20000 entries, the cap" ]'
    mkdir -p "$d/big"
    dd if=/dev/zero of="$d/big/f" bs=1048576 count=257 2> /dev/null
    tarc -cf "$d/big.tar" -C "$d/big" .
    rm -f "$d/big/f"
    api PUT "/v1/sandboxes/build/archive?path=big" "$(T)" -H 'Content-Type: application/x-tar' \
        -T "$d/big.tar"
    rm -f "$d/big.tar"
    bytes=$(json .error.message)
    check "257 MiB of files: $code $(json .error.kind): $bytes" \
        '[ "$code" = 400 ] && [ "$(json .error.kind)" = over-cap ] && [ "$bytes" = "the archive has over 268435456 bytes, the cap" ]'
    echo evil > "$d/dots/evil.txt"
    echo ok > "$d/dots/a/ok.txt"
    (cd "$d/dots/a" && tarc -P -cf "$d/dots.tar" ok.txt ../evil.txt)
    put t "$d/dots.tar"
    check "an entry ../evil.txt: $code $(json .error.kind): $(json .error.message)" \
        '[ "$code" = 400 ] && [ "$(json .error.kind)" = bad-archive ]'
    echo ok > "$d/link/ok.txt"
    ln -s ../../etc "$d/link/l"
    tarc -cf "$d/link.tar" -C "$d/link" ok.txt l
    put t "$d/link.tar"
    check "a symlink l -> ../../etc: $code $(json .error.kind): $(json .error.message)" \
        '[ "$code" = 400 ] && [ "$(json .error.kind)" = bad-archive ]'
    run build 'ls -A /home /home/user | tr "\n" " "; test ! -e /home/evil.txt && test ! -e /home/user/evil.txt && test ! -e /home/user/t && test ! -e /home/user/many && test ! -e /home/user/big'
    check "nothing of the refused archives landed: $out" '[ "$rc" = 0 ]'
    del build
    result 3 "500 files pushed, built and pulled back equal; over the caps: $cap; $bytes; ../ and a symlink out refused, nothing landed"
}

i4() {
    use "$A" y4
    create same
    check "environment y4 of $A has sandbox same: $code" '[ "$code" = 201 ]'
    good=$(T)
    api GET /v1/sandboxes/same "$good"
    check "a good token reads it: $code" '[ "$code" = 200 ]'
    left=$((EXPIRED_AT + 62 - $(date +%s)))
    if [ $left -gt 0 ]; then
        say "     waiting $left s until the token made with --ttl-secs 0 is past its 60 s of skew"
        sleep $left
    fi
    sig=${good##*.}
    c=$(printf %s "$sig" | cut -c10)
    if [ "$c" = A ]; then c=B; else c=A; fi
    badsig=${good%.*}.$(printf %s "$sig" | cut -c1-9)$c$(printf %s "$sig" | cut -c11-)
    for c4 in \
        "aud|$(tok "$A" y4 --aud not-compute)|the token's audience is not the one configured" \
        "expired|$EXPIRED|the token expired" \
        "signature|$badsig|the token's signature does not verify" \
        "kid|$(signer "$SIGNER/other" token --account "$A" --environment y4)|the token's key id is not in the jwks" \
        "tool|$(tok "$A" y4 --tool shell)|the token's tool is not compute"; do
        what=${c4%%|*}
        rest=${c4#*|}
        want=${rest#*|}
        api GET /v1/sandboxes/same "${rest%%|*}"
        check "$what: $code $(json .error.kind): $(json .error.message)" \
            '[ "$code" = 401 ] && [ "$(json .error.message)" = "$want" ]'
    done
    use "$A" x4
    api GET /v1/sandboxes/same "$(T)"
    g=$code
    run same 'echo no'
    check "environment x4 of $A gets 404 for y4's same: show $g, run $code" \
        '[ "$g" = 404 ] && [ "$code" = 404 ]'
    use "$A" y4
    del same
    result 4 "a wrong aud, an expired token, a bad signature, an unknown kid and tool shell give 401; environment x4 gets 404 for y4's sandbox"
}

i5() {
    use "$A" z5
    create z5-temp
    t1=$code
    create z5-kept '{"keep": true}'
    check "a temporary and a kept sandbox: $t1 $code" '[ "$t1$code" = 201201 ]'
    run z5-kept 'echo data > /root/data'
    send POST /v1/sandboxes/z5-kept/keep '{}'
    check "z5-kept is saved: $code, saved_bytes $(json .saved_bytes)" \
        '[ "$code" = 200 ] && [ "$(json .saved_bytes)" -gt 0 ]'
    ua=$(worker_of "$A")
    ua=${ua#* }
    files() { as "$ua" "find $STATE/workers/$ua -name 'z5-temp.*' -o -name 'z5-kept.*'" | sort; }
    files > "$OUT/i5-before"
    before=$(wc -l < "$OUT/i5-before" | tr -d ' ')
    sed "s|^$STATE/|       |" "$OUT/i5-before"
    api DELETE /v1/admin/environments/z5 "$(tok "$A" z5 --sub service:registry)"
    check "the admin delete of z5: $code $(json -c .)" '[ "$code" = 200 ] && [ "$(json .deleted)" = 2 ]'
    api GET /v1/sandboxes "$(T)"
    left=$(json '.sandboxes | length')
    api GET /v1/sandboxes/z5-kept "$(T)"
    check "z5 lists $left sandboxes; z5-kept answers $code" '[ "$left" = 0 ] && [ "$code" = 404 ]'
    after=$(files | wc -l | tr -d ' ')
    check "their files in worker $ua's folder: $before before, $after after" \
        '[ "$before" -gt 0 ] && [ "$after" = 0 ]'
    result 5 "the admin delete of z5 removed its temporary and its kept sandbox and their $before files"
}

# The calls timed for item 6: "what code ms", ms from the request's send to the answer's first
# byte at the client. first: each new account's first call, a create that starts its worker;
# again: a second create of the same accounts, whose workers run; account: GET /v1/account.
# Each sandbox is deleted after its create, between the timed calls.
timed_first() {
    for what in first again account; do
        for i in 1 2 3 4 5; do
            use "acc-n$i-$RUN" s6
            t=$(T)
            set -- -X POST -H 'Content-Type: application/json' \
                --data-binary "{\"name\": \"$what\", \"template\": \"minimal\"}" \
                "https://$HOST:$PORT/v1/sandboxes"
            [ $what = account ] && set -- "https://$HOST:$PORT/v1/account"
            r=$(curl -sS -o /dev/null --max-time 60 \
                -w '%{http_code} %{time_pretransfer} %{time_starttransfer}' \
                --cacert "$SIGNER/tls.crt" --resolve "$HOST:$PORT:127.0.0.1" \
                -H "Authorization: Bearer $t" "$@")
            echo "$what $r" | awk '{printf "%s %s %.1f\n", $1, $2, ($4 - $3) * 1000}'
            [ $what = account ] || del "$what"
        done
    done
}

i6() {
    use "$A" s6
    create base6
    check "a minimal sandbox of $A: $code" '[ "$code" = 201 ]'
    ua=$(worker_of "$A")
    ua=${ua#* }
    pod find "$STATE/shared" -type f > "$OUT/i6-shared"
    snap=$(grep -m1 '/bases/.*\.kwsnap\.zst$' "$OUT/i6-shared")
    disk=$(grep -m1 '/bases/.*\.kwdisk$' "$OUT/i6-shared")
    cache=$(grep -m1 '/cache/.*\.cwasm$' "$OUT/i6-shared")
    stats=$(pod stat -c '%n %s %Y' "$snap" "$disk" "$cache")
    for f in "$snap" "$disk" "$cache" "${snap%/*}/new-file" "$STATE/shared/cache/new-file"; do
        r=$(probe "$ua" write "$f")
        check "a write to ${f#"$STATE"/} as worker uid $ua: $r" '[ "$r" = "errno 13" ]'
    done
    r=$(probe "$ua" write "$STATE/workers/$ua/probe-write")
    as "$ua" "rm -f $STATE/workers/$ua/probe-write"
    check "the same probe writes in its own folder: $r" '[ "$r" = ok ]'
    check "the base and the cached kernel are unchanged" \
        '[ "$(pod stat -c "%n %s %Y" "$snap" "$disk" "$cache")" = "$stats" ]'
    del base6
    if [ -n "${WK_TIMED:-}" ]; then
        # shellcheck disable=SC2086 # WK_TIMED is a command line
        WK_RUN=$RUN WK_PORT=$PORT OUT=$OUT $WK_TIMED sh "$here/run.sh" --context "$CONTEXT" \
            _timed_first > "$OUT/i6-times" 2> "$OUT/i6-timed.err"
    else
        timed_first > "$OUT/i6-times"
    fi
    say "     five new accounts' first creates, their second ones and GET /v1/account, in ms from send to answer:"
    sed 's/^/       /' "$OUT/i6-times"
    median() { awk -v w="$1" '$1 == w {print $3}' "$OUT/i6-times" | sort -n | sed -n 3p; }
    ms=$(median first)
    codes=$(awk '$1 == "first" || $1 == "again" {printf "%s ", $2}' "$OUT/i6-times")
    new=0
    for i in 1 2 3 4 5; do
        use "acc-n$i-$RUN" s6
        printf '%s %s first\n%s %s again\n' "$UA" "$UE" "$UA" "$UE" >> "$OUT/made"
        [ -n "$(worker_of "$UA")" ] && new=$((new + 1))
    done
    check "each made its sandboxes ($codes) in a worker of its own ($new of 5)" \
        '[ "$codes" = "201 201 201 201 201 201 201 201 201 201 " ] && [ "$new" = 5 ]'
    check "the median first create is under 100 ms: $ms ms (a second create: $(median again) ms; GET /v1/account: $(median account) ms)" \
        '[ -n "$ms" ] && awk -v m="$ms" "BEGIN {exit !(m < 100)}"'
    result 6 "a worker cannot write a base or the cached kernel; a new account's first create takes $ms ms (median of 5)"
}

i7() {
    host=example.com
    use "$A" x7 --hosts "$host"
    create egress
    check "environment x7, whose token lists $host: $code, hosts $(json -c .hosts)" \
        '[ "$code" = 201 ] && [ "$(json -c .hosts)" = "[\"$host\"]" ]'
    run egress "wget -q -T 15 -O- http://$host/ | head -c 2000"
    check "x7's sandbox gets http://$host/: $rc, $(printf %s "$out" | grep -o '<title>[^<]*</title>')" \
        '[ "$rc" = 0 ] && printf %s "$out" | grep -q "Example Domain"'
    ip=$(probe "$(last_uid)" resolve "$host" | awk '$1 == "ok" {print $2}')
    use "$A" y7
    create egress
    check "environment y7 of the same account: $code, hosts $(json -c .hosts)" '[ "$code" = 201 ]'
    run egress "wget -q -T 15 -O- http://$host/; echo by-name \$?; wget -q -T 15 -O- --header 'Host: $host' http://$ip/; echo by-address \$?"
    blocked=$(json -c '[.blocked[] | "\(.host):\(.port)"]')
    check "y7's sandbox gets nothing, by name or at $ip: $(echo $out $err | head -c 300); blocked $blocked" \
        '[ -n "$ip" ] && printf %s "$out" | grep -q "by-name [1-9]" && printf %s "$out" | grep -q "by-address [1-9]" && ! printf %s "$out" | grep -q "Example Domain" && printf %s "$blocked" | grep -q "\"$host:80\""'
    del egress
    use "$A" x7 --hosts "$host"
    del egress
    result 7 "x7's token lists $host and its sandbox gets the page; y7's sandbox of the same account is refused (blocked $blocked)"
}

# A pod's view of TARGETs (HOST:PORT, or udp:HOST for a DNS query to HOST:53), one line each:
# "TARGET open|refused|timeout|unreach|answered|other(...)". Run by bash in a pod.
# shellcheck disable=SC2016 # the pod's script
NETPROBE='for t in "$@"; do
    case $t in
        udp:*)
            q="\x12\x34\x01\x00\x00\x01\x00\x00\x00\x00\x00\x00\x08kube-dns\x0bkube-system\x03svc\x07cluster\x05local\x00\x00\x01\x00\x01"
            o=$(timeout 3 bash -c "exec 3<>/dev/udp/${t#udp:}/53; printf \"$q\" >&3; head -c 2 <&3 | od -An -tx1" 2>&1)
            case $?:$o in 0:*12*34*) r=answered ;; 124:*) r=timeout ;; *) r="other($o)" ;; esac ;;
        *)
            o=$(timeout 5 bash -c "exec 3<>/dev/tcp/${t%:*}/${t##*:}" 2>&1)
            case $?:$o in
                0:*) r=open ;; 124:*) r=timeout ;; *refused*) r=refused ;;
                *"No route"* | *unreachable*) r=unreach ;; *) r="other($o)" ;;
            esac ;;
    esac
    echo "$t $r"
done'

# A guest's tries of the HOST:PORT words of $T with wget and nc: "TARGET wget|nc RC MESSAGE".
# shellcheck disable=SC2016 # the guest's script
GUESTPROBE='for t in $T; do
    e=$(wget -q -T 5 -O /dev/null "http://$t/" 2>&1); echo "$t wget $? $e" | tr "\n" " "; echo
    e=$(nc -w 5 "${t%:*}" "${t##*:}" < /dev/null 2>&1); echo "$t nc $? $e" | tr "\n" " "; echo
done'

# guest_reached TARGET: "yes" when a guest's wget or nc got through to it, else "no".
guest_reached() {
    awk -v t="$1" '$1 == t && $2 == "nc" && $3 == 0 {y = 1}
        $1 == t && $2 == "wget" && ($3 == 0 || $0 !~ /refused|timed out|bad address|unreachable|No route/) {y = 1}
        END {print y ? "yes" : "no"}' "$OUT/i8-guest"
}
field() { awk -v t="$1" '$1 == t {$1 = ""; sub(/^ /, ""); print}' "$2"; }

i8() {
    WALL=wk-wall-$RUN
    k apply -f - > /dev/null << EOF
apiVersion: v1
kind: Namespace
metadata:
  name: $WALL
---
apiVersion: v1
kind: Pod
metadata:
  name: control
  namespace: $WALL
spec:
  automountServiceAccountToken: false
  terminationGracePeriodSeconds: 1
  containers:
    - name: control
      image: $IMAGE
      imagePullPolicy: Never
      command: [sleep, infinity]
---
apiVersion: v1
kind: Pod
metadata:
  name: target
  namespace: $WALL
spec:
  automountServiceAccountToken: false
  terminationGracePeriodSeconds: 1
  containers:
    - name: httpd
      image: busybox:1.37.0@sha256:5b0da975d434fb4475a57a353c505122dffbe8b066b7414a3a4391e20bc41028
      command: [sh, -c, 'echo ok > /tmp/index.html && exec httpd -f -p 80 -h /tmp']
EOF
    k -n "$WALL" wait --for=condition=Ready pod/control pod/target --timeout=300s > /dev/null
    up=$?
    check "a control pod and a target pod in namespace $WALL, which has no policy" '[ "$up" = 0 ]'
    svc() { k -n "$1" get svc "$2" -o jsonpath='{.spec.clusterIP}'; }
    router_svc=$(svc "$NS" router)
    router_pod=$(kn get pod -l app=router -o jsonpath='{.items[0].status.podIP}')
    target_pod=$(k -n "$WALL" get pod target -o jsonpath='{.status.podIP}')
    api_svc=$(svc default kubernetes)
    api_ep=$(k -n default get endpointslice -l kubernetes.io/service-name=kubernetes \
        -o jsonpath='{.items[0].endpoints[0].addresses[0]}:{.items[0].ports[0].port}')
    node=$(k get node -o jsonpath='{.items[0].status.addresses[?(@.type=="InternalIP")].address}')
    dns=$(svc kube-system kube-dns)
    # The pod's default gateway, from /proc/net/route (hex, little-endian).
    gw=$(pod awk '$2 == "00000000" {print $3; exit}' /proc/net/route |
        sed 's/\(..\)\(..\)\(..\)\(..\)/\4 \3 \2 \1/' | {
        read -r a b c d && printf '%d.%d.%d.%d' "0x$a" "0x$b" "0x$c" "0x$d"
    })
    # A lookup that found nothing would drop its target from the list: each must be there.
    for a in "router Service=$router_svc" "router pod=$router_pod" "target pod=$target_pod" \
        "Kubernetes API Service=$api_svc" "Kubernetes API endpoint=$api_ep" "node=$node" \
        "kube-dns Service=$dns" "pod gateway=$gw"; do
        check "the address of the ${a%%=*}: ${a#*=}" \
            'case ${a#*=} in "" | :* | *:) false ;; *) true ;; esac'
    done
    targets="$router_svc:7878 $router_pod:7878 $target_pod:80 $api_svc:443 $api_ep $node:10250 $dns:53 $gw:80 169.254.169.254:80 ${WALL_EXTRA:-}"
    open="1.1.1.1:80 1.1.1.1:443"
    say "     targets: the router's Service and pod, a pod of $WALL, the Kubernetes API's Service and endpoint, the kubelet, kube-dns, the pod's gateway, the metadata address${WALL_EXTRA:+, then $WALL_EXTRA}; reachable: $open"
    # shellcheck disable=SC2086 # the targets are words
    k -n "$WALL" exec control -- bash -c "$NETPROBE" netprobe $targets $open "udp:$dns" > "$OUT/i8-control"
    # shellcheck disable=SC2086
    pod bash -c "$NETPROBE" netprobe $targets $open "udp:$dns" > "$OUT/i8-pod"
    use "$A" w8 --plan open --network open
    create wall
    check "a sandbox whose network is open: $code" '[ "$code" = 201 ]'
    run wall "T='$targets $open'; $GUESTPROBE
        nslookup kubernetes.default.svc.cluster.local $dns > /dev/null 2>&1; echo dns-kube-dns \$?
        nslookup kubernetes.default.svc.cluster.local > /dev/null 2>&1; echo dns-own \$?
        wget -q -T 5 -O /dev/null https://kubernetes.default.svc/ 2>&1; echo api-by-name \$?"
    printf '%s\n%s\n' "$out" "$err" > "$OUT/i8-guest"
    wu=$(last_uid)
    say "     each target: control pod | sandboxes pod (its network, root, not confined) | a worker (uid $wu) | a guest"
    for t in $targets $open; do
        c=$(field "$t" "$OUT/i8-control")
        p=$(field "$t" "$OUT/i8-pod")
        w=$(probe "$wu" connect "$t")
        g=$(guest_reached "$t")
        say "     $t: control $c | pod $p | worker $w | guest reached: $g"
        case " $open " in
            *" $t "*)
                check "$t is reachable from all four" \
                    '[ "$c" = open ] && [ "$p" = open ] && [ "$w" = ok ] && [ "$g" = yes ]'
                continue
                ;;
        esac
        case $c in
            open | refused) ;;
            *)
                case $t in
                    169.254.169.254:*) say "       no control: nothing answers $t in this cluster" ;;
                    *) check "the control pod reaches $t" false ;;
                esac
                ;;
        esac
        check "$t is out of reach of the sandboxes pod, a worker and a guest" \
            '{ [ "$p" = timeout ] || [ "$p" = unreach ]; } && [ "$g" = no ] && case $w in "errno 13" | "errno 101" | "errno 110" | "errno 113" | "failed: connection timed out") true ;; *) false ;; esac'
    done
    w=$(probe "$wu" connect 127.0.0.1:7879)
    check "a worker cannot reach its supervisor's port 127.0.0.1:7879: $w" '[ "$w" = "errno 13" ]'
    c=$(field "udp:$dns" "$OUT/i8-control")
    p=$(field "udp:$dns" "$OUT/i8-pod")
    check "a DNS query to kube-dns over UDP: control $c, sandboxes pod $p" \
        '[ "$c" = answered ] && [ "$p" = timeout ]'
    g=$(grep -E '^(dns-|api-by-name)' "$OUT/i8-guest" | tr '\n' ' ')
    check "a guest's lookups of kubernetes.default.svc fail: $g" \
        'printf %s "$g" | grep -q "dns-kube-dns [1-9]" && printf %s "$g" | grep -q "dns-own [1-9]" && printf %s "$g" | grep -q "api-by-name [1-9]"'
    lk=$(pod getent hosts kubernetes.default.svc.cluster.local 2> /dev/null)
    lk="exit $? $lk"
    doh=$(probe "$wu" resolve kubernetes.default.svc.cluster.local)
    check "the sandboxes pod's own lookup (nameserver 127.0.0.1) fails: getent $lk; a worker's DoH lookup: $doh" \
        '[ "$lk" = "exit 2 " ] && [ "$doh" = "not found" ]'
    mirror=$(probe "$wu" resolve dl-cdn.alpinelinux.org)
    check "a worker's DoH lookup of a mirror: $mirror" '[ "${mirror%% *}" = ok ]'
    del wall
    k delete namespace "$WALL" --wait=false > /dev/null && WALL=
    result 8 "from a guest, a worker and the sandboxes pod, the router, the service and pod ranges, the Kubernetes API, kube-dns, the gateway and the metadata address are out of reach; the internet on 80 and 443 is not"
}

# The forks timed: "i code ms" each, from send to answer at the client; each child is deleted.
timed_forks() {
    for i in 0 1 2 3 4 5; do
        r=$(curl -sS -o /dev/null --max-time 300 \
            -w '%{http_code} %{time_pretransfer} %{time_starttransfer}' \
            --cacert "$SIGNER/tls.crt" --resolve "$HOST:$PORT:127.0.0.1" -X POST \
            -H "Authorization: Bearer $(T)" -H 'Content-Type: application/json' \
            --data-binary "{\"new_name\": \"big-$i\"}" \
            "https://$HOST:$PORT/v1/sandboxes/big/fork")
        echo "$i $r" | awk '{printf "%s %s %.1f\n", $1, $2, ($4 - $3) * 1000}'
        del "big-$i"
    done
}

forks() {
    use "$A" f9
    create big '{"disk_mib": 4096}'
    check "a sandbox with a 4096 MiB disk: $code" '[ "$code" = 201 ]'
    run big 'dd if=/dev/zero bs=1M count=512 2> /dev/null | tr "\0" x > /root/big && sync && ls -l /root/big' \
        '{"timeout_ms": 600000}'
    check "512 MiB written in the guest: $rc $out" '[ "$rc" = 0 ]'
    fs=$(pod stat -f -c %T "$STATE")
    if [ -n "${WK_TIMED:-}" ]; then
        # shellcheck disable=SC2086 # WK_TIMED is a command line
        WK_RUN=$RUN WK_PORT=$PORT OUT=$OUT $WK_TIMED sh "$here/run.sh" --context "$CONTEXT" \
            _timed_forks > "$OUT/fork-times" 2> "$OUT/fork-timed.err"
    else
        timed_forks > "$OUT/fork-times"
    fi
    awk '$1 ~ /^[0-5]$/ && NF == 3' "$OUT/fork-times" > "$OUT/forks"
    sed 's/^/       fork /' "$OUT/forks"
    ms=$(sed 1d "$OUT/forks" | awk '{print $3}' | sort -n | sed -n 3p)
    codes=$(awk '{printf "%s ", $2}' "$OUT/forks")
    check "six forks: $codes" '[ "$codes" = "201 201 201 201 201 201 " ]'
    del big
    result fork "a fork of a 4096 MiB disk with 512 MiB written, on $fs: median $ms ms of 5, after one"
}

# At the end of a run: deletes each sandbox the run made (one that was deleted answers 404) and
# the wall namespace if item 8 did not get to it, ends the forward and removes a temporary OUT.
cleanup() {
    if [ -f "$OUT/made" ] && [ -n "$PORT" ]; then
        sort -u "$OUT/made" | while read -r a e s; do
            use "$a" "$e"
            del "$s"
        done
    fi
    [ -z "$WALL" ] || k delete namespace "$WALL" --wait=false > /dev/null 2>&1
    [ -z "$FWD" ] || kill "$FWD" 2> /dev/null
    [ -n "$OUT_KEEP" ] || rm -rf "$OUT"
}

# The timed parts, run again as their own process under WK_TIMED, in the run's OUT.
case ${1:-} in
    _timed_first) n=100000; timed_first; exit 0 ;;
    _timed_forks) n=100000; use "$A" f9; timed_forks; exit 0 ;;
esac

items=${*:-1 2 3 4 5 6 7 8}
for i in $items; do
    case $i in 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | fork) ;; *) usage ;; esac
done
OUT=${OUT:-$(mktemp -d)}
mkdir -p "$OUT/tokens" "$OUT/calls"
trap cleanup EXIT
trap 'exit 130' INT TERM
gone=
[ -n "$OUT_KEEP" ] || gone=" (a temporary folder, removed at the end: name OUT to keep it)"
say "run $RUN: items $items; calls and answers in $OUT$gone"
say "config.toml is deploy/k8s/config.yaml's config but for [server], [plans.open] and warm_profiles"
forward && ready && listening || exit 1
case " $items " in
    *" 4 "*)
        EXPIRED=$(tok "$A" y4 --ttl-secs 0)
        EXPIRED_AT=$(date +%s)
        ;;
esac
for i in $items; do
    bad=0
    say "item $i"
    case $i in fork) forks ;; *) "i$i" ;; esac
done
say "$passed of $((passed + failed)) PASS"
[ "$failed" = 0 ]
