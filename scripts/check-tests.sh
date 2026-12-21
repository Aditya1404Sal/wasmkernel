#!/bin/bash
# SPDX-License-Identifier: MIT
# Copyright (C) 2026 unkernel contributors
#
# Runs `cargo test` with the full check's rules (AGENTS.md, "Checks"):
#   scripts/check-tests.sh NAME THREADS CARGO_TEST_ARGS...
# A failed test runs again alone 3 times: 3 passes mean only the load failed it. A real-kernel test that
# found no kernel set or test file says `skipped:` and passes, so an unexpected skip fails the check.
# The logs go to $CHECK_LOGS (default target/check-logs).
set -uo pipefail
name=$1 threads=$2
shift 2
logs=${CHECK_LOGS:-target/check-logs}
mkdir -p "$logs"
log=$logs/$name.log
say() { echo "$*" | tee -a "${GITHUB_STEP_SUMMARY:-/dev/null}"; }

# The ring latency test (a_ring_round_trip...) needs a quiet machine, so it never runs beside others.
cargo test --no-fail-fast "$@" -- --show-output --test-threads="$threads" \
	--skip a_ring_round_trip >"$log" 2>&1
code=$?
failed=$(sed -nE 's/^test (.*) \.\.\. FAILED$/\1/p' "$log" | sort -u)
if [ $code -ne 0 ] && [ -z "$failed" ]; then
	tail -n 80 "$log"
	say "$name: cargo test failed before or outside a test (exit $code)"
	exit 1
fi

bad=0
for t in $failed; do
	for i in 1 2 3; do
		again=$logs/$name.alone-${t//:/_}-$i.log
		cargo test "$@" -- "$t" --exact --show-output --test-threads=1 >"$again" 2>&1
		if ! grep -qxF "test $t ... ok" "$again"; then
			tail -n 60 "$again"
			say "$name: $t failed alone (run $i of 3)"
			bad=1
			continue 2
		fi
	done
	say "$name: $t failed under load, passed alone 3 of 3"
done

# The skips that belong to the platform or to a kernel set without lane support.
if grep -E '(^|[^a-z])skipped( [^ :]+)?:' "$log" | grep -v -e 'refuses names that are not UTF-8' \
	-e 'up-mount.kwsnap was made on macOS' -e 'stop root' -e 'has no lane support'; then
	say "$name: a test skipped for a missing file or variable"
	bad=1
fi
passed=$(grep -cE '^test .* \.\.\. ok$' "$log")
say "$name: $passed passed, $(echo "$failed" | grep -c .) failed in the full run"
[ "$passed" -gt 0 ] || { say "$name: no test ran"; bad=1; }
exit $bad
