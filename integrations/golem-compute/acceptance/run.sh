#!/bin/sh
# SPDX-License-Identifier: MIT
# Copyright (C) 2026 unkernel contributors
#
# The compute tool's end-to-end acceptance on a local Golem: spec section 9, items 1 to 8.
# It starts nothing itself. Before it runs: wasmkernel-server runs with acceptance/config.toml,
# a local Golem runs, `golem deploy` of integrations/golem-compute published the tool, and
# `golem deploy` of acceptance/agent deployed the test agent. Scenarios 3 and 7 restart
# processes through commands the caller gives:
#   ACC_SERVICE_RESTART  stops the service with SIGTERM and starts it again, ready (scenario 3)
#   ACC_GOLEM_KILL       kills the Golem server with SIGKILL (scenario 7)
#   ACC_GOLEM_START      starts it again without --clean and waits until it is ready (scenario 7)
# Also: ACC_STATE (the service's state_dir, required), GOLEM_CLI (default golem-cli),
# GOLEM_CLI_CONFIG (the CLI's --config-dir, default ~/.golem), ACC_OUT (where each scenario's
# output goes, default a new temporary folder).
#
# Usage: run.sh [scenario...]   scenarios: list 1 2 3 4 5 6 7 8 (default: all, in this order),
# and cleanup, which deletes item 1's kept sandbox.
# Prints PASS or FAIL per scenario, and exits 1 if one failed.
#        run.sh config          prints config.toml with ACC_STATE and ACC_KERNEL_SET (the kernel
#                               set's folder) filled in, for the service's --config.
set -u
here=$(cd "$(dirname "$0")" && pwd)
if [ "${1:-}" = config ]; then
    : "${ACC_STATE:?set ACC_STATE to the service state_dir}"
    : "${ACC_KERNEL_SET:?set ACC_KERNEL_SET to the kernel set folder}"
    sed -e "s|\${ACC_STATE}|$ACC_STATE|" -e "s|\${ACC_KERNEL_SET}|$ACC_KERNEL_SET|" \
        "$here/config.toml"
    exit
fi
AGENT_DIR=$here/agent
GOLEM_CLI=${GOLEM_CLI:-golem-cli}
CLI_CONFIG=${GOLEM_CLI_CONFIG:-$HOME/.golem}
STATE=${ACC_STATE:?set ACC_STATE to the service state_dir}
OUT=${ACC_OUT:-$(mktemp -d)}
mkdir -p "$OUT"
RUN=$(date +%s)
passed=0
failed=0

say() { echo "$(date '+%H:%M:%S') $*"; }

# -A: golem-cli takes the topmost golem.yaml above the folder, here the tool's own app.
golem_cli() {
    (cd "$AGENT_DIR" && "$GOLEM_CLI" --config-dir "$CLI_CONFIG" -A "$AGENT_DIR/golem.yaml" -L "$@")
}

# The text an agent method returned, from the CLI's JSON document on stdin.
method_result() { jq -r '.resultJson.value.value // empty'; }

# invoke FILE AGENT METHOD [ARG...]: calls ComputeTester("AGENT-RUN").METHOD (new agents each
# run, so each gets the card of the deployed revision), keeps the CLI's
# document in $OUT/FILE.cli and the method's JSON text in $OUT/FILE.json, and prints the latter.
invoke() {
    file=$1 agent=$2 method=$3
    shift 3
    golem_cli -F json agent invoke -n "ComputeTester(\"$agent-$RUN\")" "$method" "$@" \
        > "$OUT/$file.cli" 2> "$OUT/$file.err"
    method_result < "$OUT/$file.cli" > "$OUT/$file.json"
    cat "$OUT/$file.json"
}

# recorded KEY FILE AGENT: the recorded result of ComputeTester("AGENT-RUN")'s invocation with
# the idempotency key KEY, read with `invocation get` (a repeated `agent invoke` with the key of a
# finished invocation is refused as an attempt conflict at this Golem version).
recorded() {
    key=$1 file=$2 agent=$3
    golem_cli -F json invocation get --agent "ComputeTester(\"$agent-$RUN\")" \
        --idempotency-key "$key" > "$OUT/$file.cli" 2> "$OUT/$file.err"
    jq -r '.result.value.value.value // empty' < "$OUT/$file.cli" > "$OUT/$file.json"
    cat "$OUT/$file.json"
}

# holds JSON FILTER: whether the jq FILTER is true on JSON.
holds() { [ -n "$1" ] && printf '%s' "$1" | jq -e "$2" > /dev/null 2>&1; }

# result N OK DETAIL [JSON]: counts and prints the scenario's PASS (OK = 0) or FAIL.
result() {
    if [ "$2" = 0 ]; then
        passed=$((passed + 1))
        say "PASS $1: $3"
    else
        failed=$((failed + 1))
        say "FAIL $1: $3"
        [ -n "${4:-}" ] && say "     got: $(printf '%s' "$4" | head -c 2000)"
    fi
}

# verdict N JSON FILTER DETAIL: PASS when the jq FILTER is true on JSON.
verdict() {
    holds "$2" "$3"
    result "$1" $? "$4" "$2"
}

usage_events() { cat "$STATE"/usage/*.jsonl 2>/dev/null; }
keyed_answers() { ls "$STATE/idempotency" 2>/dev/null | sort; }

s_list() {
    r=$(invoke list fresh list)
    verdict list "$r" '. == []' "a new account lists no sandbox: $r"
}

s1() {
    r=$(invoke s1 a1 s1_python)
    S1=$(printf '%s' "$r" | jq -r '.create.name // empty')
    echo "$S1" > "$OUT/s1.name"
    verdict 1 "$r" '.create.template == "python" and .create.cpus == 2
        and .create.memory_mib == 1024 and .create.disk_mib == 2048
        and .python.exit_code == 0 and .python.stdout == "42\n"
        and .write.bytes == 25 and .read.content == "hello from a golem agent\n"
        and (.before_install.stdout | test("rc=1"))
        and .pip.exit_code == 0 and (.pip.stdout | test("0[.]9[.]0"))
        and .env.stdout == "hello-from-env\n"' \
        "python sandbox $S1: print, write and read, pip install from PyPI, --env reaches the guest"
}

s1_name() { [ -n "${S1:-}" ] || S1=$(cat "$OUT/s1.name" 2>/dev/null); echo "$S1"; }

s2() {
    n=$(s1_name)
    r=$(invoke s2 a1 s2_network "\"$n\"")
    verdict 2 "$r" '.run.exit_code == 0
        and ([.run.stdout | split("\n")[] | select(. != "")] | length == 5)
        and ([.run.stdout | split("\n")[] | select(test(" ok$"))] | length == 0)
        and ([.run.blocked[] | select(.host == "example.org")] | length > 0)' \
        "example.org, 10.0.0.1, 127.0.0.1, 169.254.169.254 and port 25 fail; blocked: $(printf '%s' "$r" | jq -c '[.run.blocked[]? | "\(.host):\(.port)"]')"
}

s3() {
    n=$(s1_name)
    k=$(invoke s3-keep a1 s3_keep "\"$n\"")
    say "     keep of $n: $(printf '%s' "$k" | jq -c .)"
    if [ -z "${ACC_SERVICE_RESTART:-}" ]; then
        verdict 3 "" false "needs ACC_SERVICE_RESTART"
        return
    fi
    sh -c "$ACC_SERVICE_RESTART" > "$OUT/s3-restart.log" 2>&1 || say "     the restart command failed"
    r=$(invoke s3-check a1 s3_check "\"$n\"")
    verdict 3 "{\"keep\": ${k:-null}, \"after\": ${r:-null}}" '.keep.keep.saved_bytes > 0
        and .after.read.content == "hello from a golem agent\n"
        and .after.package.exit_code == 0 and (.after.package.stdout | test("0[.]9[.]0"))
        and ([.after.list[] | select(.keep)] | length == 1)' \
        "kept $n in $(printf '%s' "$k" | jq -r .keep_ms) ms; after a service restart the file and the package are there"
}

s4() {
    r=$(invoke s4 a1 s4_disk)
    verdict 4 "$r" '(.fill.stderr | test("No space left on device"))
        and (.fill.stdout | test("rc=0") | not)' \
        "a 1100 MiB write on a 1024 MiB disk: $(printf '%s' "$r" | jq -r '.fill.stderr' | grep -m1 'No space' )"
}

s5() {
    r=$(invoke s5 a1 s5_caps)
    verdict 5 "$r" '(.over_cpus.error | test("OverCap") and test("4"))
        and (.over_memory.error | test("OverCap") and test("2048"))
        and (.quota.error | test("Quota"))' \
        "cpus 8: $(printf '%s' "$r" | jq -r .over_cpus.error); quota after $(printf '%s' "$r" | jq '.made_before_quota | length') more: $(printf '%s' "$r" | jq -r .quota.error)"
}

s6() {
    one=$(invoke s6-create-a1 a1 s6_create | jq -r '.name // empty')
    two=$(invoke s6-create-a2 a2 s6_create | jq -r '.name // empty')
    other=$(invoke s6-run-in a2 s6_run_in "\"$one\"")
    asb=$(invoke s6-as-b a1 s6_as_b "\"$one\"")
    invoke s6-delete-1 a1 delete "\"$one\"" > /dev/null
    invoke s6-delete-2 a2 delete "\"$two\"" > /dev/null
    verdict 6 "{\"one\": \"$one\", \"two\": \"$two\", \"other\": ${other:-null}, \"b\": ${asb:-null}}" '
        .one as $one | (.one | test("^sb-[0-9a-f]{8}$")) and (.two | test("^sb-[0-9a-f]{8}$")) and .one != .two
        and .other.exit_code == 0 and .other.stdout == "from-the-other-agent\n"
        and ([.b.run, .b.read, .b.keep, .b.fork, .b.delete] | all(.error | test("NotFound")))
        and ([.b.list_b[] | select(.name == $one)] | length == 0)
        and ([.b.list_a[] | select(.name == $one)] | length == 1)' \
        "two agents got $one and $two; a2 ran in $one; account B got NotFound for run, read-file, keep, fork, delete"
}

# s7_wait_profile BEFORE: waits until a profile folder that is not in BEFORE appears.
s7_wait_profile() {
    i=0
    while [ $i -lt 600 ]; do
        now=$(ls "$STATE/profiles" 2>/dev/null | sort)
        [ -n "$(comm -13 "$1" /dev/stdin <<EOF
$now
EOF
)" ] && return 0
        i=$((i + 1))
        sleep 0.1
    done
    return 1
}

# wait_for PID SECONDS: waits for the process to end, and stops it after SECONDS.
wait_for() {
    i=0
    while kill -0 "$1" 2> /dev/null; do
        i=$((i + 1))
        if [ $i -gt $(($2 * 5)) ]; then
            say "     the invocation's CLI did not finish in $2 s"
            kill "$1" 2> /dev/null
            break
        fi
        sleep 0.2
    done
    wait "$1" 2> /dev/null
}

# stored_answers BEFORE AFTER: the keyed answers stored between the two listings, oldest
# first, as a JSON array of {stored_at, body}.
stored_answers() {
    comm -13 "$1" "$2" | while read -r f; do
        jq -c '{stored_at, body: (.body_b64 | @base64d | fromjson? // .)}' "$STATE/idempotency/$f"
    done | jq -s 'sort_by(.stored_at)'
}

s7() {
    if [ -z "${ACC_GOLEM_KILL:-}" ] || [ -z "${ACC_GOLEM_START:-}" ]; then
        result 7 1 "needs ACC_GOLEM_KILL and ACC_GOLEM_START"
        return
    fi
    # A run of sleep 20 that counts itself; Golem killed after 5 s and started again. The CLI
    # of the killed invocation reconnects and gets its result; `invocation get` reads it again.
    n=$(invoke s7-prepare a7 s7_prepare | jq -r '.name // empty')
    key=acc-$RUN-s7-run
    keyed_answers > "$OUT/s7-run.keys-before"
    golem_cli -F json agent invoke -n -i "$key" "ComputeTester(\"a7-$RUN\")" s7_run "\"$n\"" \
        > "$OUT/s7-run-killed.cli" 2> "$OUT/s7-run-killed.err" &
    cli=$!
    sleep 5
    sh -c "$ACC_GOLEM_KILL" > "$OUT/s7-run-kill.log" 2>&1
    sh -c "$ACC_GOLEM_START" > "$OUT/s7-run-start.log" 2>&1
    wait_for $cli 300
    first=$(method_result < "$OUT/s7-run-killed.cli")
    again=$(recorded "$key" s7-run a7)
    keyed_answers > "$OUT/s7-run.keys-after"
    runs=$(usage_events | jq -c --arg n "$n" 'select(.event == "run" and .name == $n)' | jq -s .)
    stored=$(stored_answers "$OUT/s7-run.keys-before" "$OUT/s7-run.keys-after")
    count=$(invoke s7-count a7 s7_count "\"$n\"")
    invoke s7-delete-run a7 delete "\"$n\"" > /dev/null
    one="{\"result\": ${first:-null}, \"again\": ${again:-null}, \"runs\": $runs,
         \"stored\": $stored, \"count\": ${count:-null}}"
    printf '%s\n' "$one" > "$OUT/s7-run.evidence.json"
    holds "$one" '.result.exit_code == 0 and (.result.stdout | test("^[0-9a-f-]{36}\n$"))
        and .again == .result and (.runs | length == 1) and (.stored | length == 1)
        and (.stored[0].body.stdout_b64 | @base64d) == .result.stdout
        and .count.stdout == "1\n"'
    ok_run=$?
    say "     run: $(printf '%s' "$one" | jq -c '{result: .result.stdout, again: .again.stdout,
        runs: [.runs[] | {at, duration_ms}], stored: [.stored[] | {stored_at, stdout: (.body.stdout_b64 | @base64d)}],
        counter: .count.stdout}')"

    # A create that builds a new base; Golem killed once the base build starts.
    key=acc-$RUN-s7-create
    t0=$(date +%s)
    ls "$STATE/profiles" 2>/dev/null | sort > "$OUT/s7-create.profiles-before"
    keyed_answers > "$OUT/s7-create.keys-before"
    golem_cli -F json agent invoke -n -i "$key" "ComputeTester(\"a7-$RUN\")" s7_create \
        > "$OUT/s7-create-killed.cli" 2> "$OUT/s7-create-killed.err" &
    cli=$!
    # A new profile folder means the create is building its base, so it is in flight now.
    inflight=true
    s7_wait_profile "$OUT/s7-create.profiles-before" || {
        inflight=false
        say "     no new profile appeared: the create was not in flight at the kill (state_dir not fresh?)"
    }
    killed=$(date +%s)
    sh -c "$ACC_GOLEM_KILL" > "$OUT/s7-create-kill.log" 2>&1
    sh -c "$ACC_GOLEM_START" > "$OUT/s7-create-start.log" 2>&1
    wait_for $cli 300
    made=$(method_result < "$OUT/s7-create-killed.cli")
    again=$(recorded "$key" s7-create a7)
    keyed_answers > "$OUT/s7-create.keys-after"
    creates=$(usage_events | jq -c --argjson t "$t0" \
        'select(.event == "create" and .cpus == 1 and .memory_mib == 512 and .at >= $t)' | jq -s 'sort_by(.at)')
    stored=$(stored_answers "$OUT/s7-create.keys-before" "$OUT/s7-create.keys-after")
    listed=$(invoke s7-list a7 list)
    for m in $(printf '%s' "$creates" | jq -r '.[].name'); do
        invoke s7-delete-create a7 delete "\"$m\"" > /dev/null
    done
    two="{\"inflight\": $inflight, \"result\": ${made:-null}, \"again\": ${again:-null}, \"creates\": $creates, \"t0\": $t0,
         \"killed\": $killed, \"stored\": $stored, \"listed\": ${listed:-null}}"
    printf '%s\n' "$two" > "$OUT/s7-create.evidence.json"
    holds "$two" '.inflight and .result.template == "python" and .result.cpus == 1 and .again == .result
        and (.creates | length == 1) and .creates[0].name == .result.name
        and .creates[0].at >= .killed and (.stored | length == 1)
        and (.t0 as $t | [.listed[] | select(.cpus == 1 and .memory_mib == 512 and .created_at >= $t)] | length == 1)'
    ok_create=$?
    say "     create: $(printf '%s' "$two" | jq -c '{result: .result.name, again: .again.name, killed,
        creates: [.creates[] | {name, at}], stored: [.stored[] | {stored_at, name: .body.name}]}')"

    [ $ok_run = 0 ] && [ $ok_create = 0 ]
    result 7 $? "Golem killed during a run and during a create: one run and one create on the server, the invocations end with the first answer, the counter has one line"
}

s8() {
    r=$(invoke s8 a8 s8_create)
    n=$(printf '%s' "$r" | jq -r '.name // empty')
    find "$STATE/profiles" -name "$n.*" > "$OUT/s8.files-before"
    say "     $n has $(grep -c . "$OUT/s8.files-before") disk file(s); waiting 100 s (1 idle minute, a 30 s sweep)"
    sleep 100
    listed=$(invoke s8-list a8 list)
    find "$STATE/profiles" -name "$n.*" > "$OUT/s8.files-after"
    verdict 8 "{\"made\": ${r:-null}, \"listed\": ${listed:-null}, \"before\": $(grep -c . "$OUT/s8.files-before"),
               \"after\": $(grep -c . "$OUT/s8.files-after")}" '
        .made.name as $n | .made.idle_minutes == 1 and .before > 0 and .after == 0
        and ([.listed[] | select(.name == $n)] | length == 0)' \
        "temporary $n (1 idle minute) is gone after 100 s, with its disk files"
}

cleanup() {
    n=$(s1_name)
    [ -n "$n" ] && invoke cleanup a1 delete "\"$n\"" > /dev/null
}

say "acceptance run $RUN, output in $OUT"
[ $# -gt 0 ] || set -- list 1 2 3 4 5 6 7 8
for s in "$@"; do
    case $s in
        list) s_list ;;
        1 | 2 | 3 | 4 | 5 | 6 | 7 | 8) "s$s" ;;
        cleanup) cleanup ;;
        *) say "unknown scenario $s" ;;
    esac
done
say "$passed passed, $failed failed"
[ "$failed" = 0 ]
