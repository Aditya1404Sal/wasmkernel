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
    codesign --entitlements "$plist" --force -s - "$1"
}

# The test binary must carry the entitlement: stop here rather than fail later in Hypervisor.framework.
sign "$bin" || {
    echo "macos-sign-run: could not sign $bin" >&2
    exit 1
}
# A test binary sits in target/<profile>/deps; the CLI is target/<profile>/wasmkernel.
profile_dir=$(cd "$(dirname "$bin")/.." 2>/dev/null && pwd)
for cli in "$profile_dir/wasmkernel" "$profile_dir"/../*/wasmkernel; do
    [ -f "$cli" ] && { sign "$cli" || echo "macos-sign-run: could not sign $cli" >&2; }
done
exec "$@"
