#!/bin/sh
# SPDX-License-Identifier: MIT
# Copyright (C) 2026 unkernel contributors
#
# Cargo runner on macOS: sign the test binary (and the built CLI) with the hypervisor
# entitlement, then run it. Usage: macos-sign-run.sh BIN ARGS...

here=$(cd "$(dirname "$0")" && pwd)
plist="$here/hypervisor.entitlements"
bin=$1

sign() {
    codesign --entitlements "$plist" --force -s - "$1" 2>/dev/null || echo "macos-sign-run: could not sign $1" >&2
}

sign "$bin"
# A test binary sits in target/<profile>/deps; the CLI is target/<profile>/wasmkernel.
profile_dir=$(cd "$(dirname "$bin")/.." 2>/dev/null && pwd)
for cli in "$profile_dir/wasmkernel" "$profile_dir"/../*/wasmkernel; do
    [ -f "$cli" ] && sign "$cli"
done
exec "$@"
