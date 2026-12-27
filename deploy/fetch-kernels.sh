#!/bin/sh
# SPDX-License-Identifier: MIT
# Copyright (C) 2026 unkernel contributors
#
# Fetches the pinned kernel set (set R, `Download::pinned()`) into DIR and checks it against the
# hashes of kernel/SHA256SUMS.R, which are the ones the Rust code pins. DIR then holds smp.wasm,
# alpine.erofs and a SHA256SUMS that lists both: a folder for `KernelSet::from_dir`. A file that
# is already in DIR with the right hash is kept. Any mismatch is an error and exit 1.
#
#   sh deploy/fetch-kernels.sh /opt/wasmkernel/kernels/d972500-d7.1-wkcpu.2-vdso.2-fence.1
#
# KERNELS_URL replaces the folder the files come from (any URL curl reads, such as file://);
# without it, curl takes https only, redirects included. Either way the hashes decide.
set -eu

if [ $# -ne 1 ]; then
    sed -n '5,13p' "$0" >&2
    exit 2
fi
dir=$1
here=$(cd "$(dirname "$0")" && pwd)
sums=$here/../kernel/SHA256SUMS.R
if [ -n "${KERNELS_URL:-}" ]; then
    url=$KERNELS_URL
    set --
else
    url=https://github.com/Aditya1404Sal/wasmkernel/releases/download/kernels-d972500-d7.1-wkcpu.2-vdso.2-fence.1
    set -- --proto =https --proto-redir =https
fi
url=${url%/}

if command -v sha256sum >/dev/null 2>&1; then
    sha() { sha256sum "$1" | cut -d' ' -f1; }
    check() { (cd "$dir" && sha256sum -c SHA256SUMS); }
else
    sha() { shasum -a 256 "$1" | cut -d' ' -f1; }
    check() { (cd "$dir" && shasum -a 256 -c SHA256SUMS); }
fi

mkdir -p "$dir"
grep -E '  (smp\.wasm|alpine\.erofs)$' "$sums" >"$dir/SHA256SUMS"
if [ "$(wc -l <"$dir/SHA256SUMS")" -ne 2 ]; then
    echo "fetch-kernels: $sums does not list smp.wasm and alpine.erofs" >&2
    exit 1
fi

for name in smp.wasm alpine.erofs; do
    want=$(grep "  $name\$" "$dir/SHA256SUMS" | cut -d' ' -f1)
    if [ -f "$dir/$name" ] && [ "$(sha "$dir/$name")" = "$want" ]; then
        continue
    fi
    curl "$@" --fail --location --silent --show-error --retry 3 --output "$dir/$name.part" "$url/$name"
    mv "$dir/$name.part" "$dir/$name"
done
check
