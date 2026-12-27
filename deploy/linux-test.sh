#!/bin/sh
# SPDX-License-Identifier: MIT
# Copyright (C) 2026 unkernel contributors
#
# Runs a command as root in a Linux container (Docker; OrbStack on a Mac), with this checkout at
# /src, the cargo target folder and registry on a volume, and a kernel set mounted read-only:
#
#   sh deploy/linux-test.sh cargo test -p wasmkernel-server --test confine -- --ignored
#
# --pod runs test binaries that a plain run built, as the sandbox pod runs: no capability but
# SETUID and SETGID, no new privileges, and Docker's default seccomp profile, which is close to
# the pod's RuntimeDefault. Cargo never runs in this mode.
#
#   WASMKERNEL_TEST_CONFINE=1 sh deploy/linux-test.sh --pod /target/release/deps/workers-<hash>
#
# KERNELS: a folder of kernel sets; SET (default d972500-d7.1) inside it is WASMKERNEL_TEST_SET.
# Without KERNELS the tests that boot a kernel print their skip line. TARGET_VOLUME (default
# wasmkernel-target) holds /target; TARGET_DIR (default /target) is CARGO_TARGET_DIR.
set -eu

pod=
if [ "${1:-}" = --pod ]; then
    pod=1
    shift
fi
if [ $# -eq 0 ]; then
    sed -n '5,18p' "$0" >&2
    exit 2
fi
src=$(cd "$(dirname "$0")/.." && pwd)

set -- "${IMAGE:-rust:1.95-bookworm}" sh -c 'mkdir -p "$TMPDIR" && exec "$@"' sh "$@"
if [ -n "$pod" ]; then
    # TMPDIR is the container's own: what root without CAP_DAC_OVERRIDE cannot remove goes with it.
    set -- --cap-drop ALL --cap-add SETUID --cap-add SETGID \
        --security-opt no-new-privileges -e TMPDIR=/tmp "$@"
else
    # Only the server's own filter is under test. TMPDIR on the volume, a btrfs on OrbStack.
    set -- --security-opt seccomp=unconfined -e TMPDIR=/target/tmp "$@"
fi
if [ -n "${KERNELS:-}" ]; then
    set -- -v "$KERNELS:/kernels:ro" -e "WASMKERNEL_TEST_SET=/kernels/${SET:-d972500-d7.1}" "$@"
fi
exec docker run --rm --tmpfs /small:size=128m \
    -v "$src:/src" -v "${TARGET_VOLUME:-wasmkernel-target}:/target" \
    -e "CARGO_TARGET_DIR=${TARGET_DIR:-/target}" -e CARGO_HOME=/target/cargo-home \
    -e WASMKERNEL_TEST_CONFINE -e WASMKERNEL_TEST_TIMED -e RUST_BACKTRACE \
    -e CARGO_PROFILE_RELEASE_LTO -e CARGO_PROFILE_RELEASE_CODEGEN_UNITS \
    -e CARGO_PROFILE_RELEASE_INCREMENTAL \
    -w /src "$@"
