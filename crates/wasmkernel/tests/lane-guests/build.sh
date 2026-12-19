#!/bin/sh
# SPDX-License-Identifier: MIT
# Copyright (C) 2026 unkernel contributors
#
# Builds the native lane's test guests, static aarch64 Linux programs, into OUT: the folder
# lanetest.rs reads through WASMKERNEL_TEST_LANE_GUESTS.
#   sh build.sh OUT [UNKERNEL]
# CC is an aarch64-linux-musl C compiler (default: zig cc -target aarch64-linux-musl).
# With UNKERNEL, an unkernel tree, it also builds kwemu's A64 guests (test/guest/a64/*.c and
# test/guest/kbench.c) into OUT/a64 with unkernel's flags (clang's), linking clearcache.c in
# place of the toolchain's __clear_cache.
set -eu
[ $# -ge 1 ] || { sed -n '5,11p' "$0" >&2; exit 2; }
out=$1
unkernel=${2:-}
src=$(cd "$(dirname "$0")" && pwd)
CC=${CC:-zig cc -target aarch64-linux-musl -mcpu=generic}

mkdir -p "$out"
for g in segv sigill prot munmap spin stress hotemu bigheap fptrap rewrite mrssweep vdso; do
    $CC -static -O2 -Wall -Werror -pthread -o "$out/$g" "$src/$g.c"
done
[ -n "$unkernel" ] || exit 0

# As unkernel's build.zig builds them: ReleaseFast, gnu11, no auto-vectorizing, libm.
a64() {
    $CC -static -O3 -std=gnu11 -Wall -fno-vectorize -fno-slp-vectorize -o "$out/a64/$1" "$2" \
        "$src/clearcache.c" -lm
}
mkdir -p "$out/a64"
for g in hello inttest simdmovetest cryptotest atomictest lsetest simdtest fptest simdfptest dottest bench; do
    a64 "$g" "$unkernel/test/guest/a64/$g.c"
done
a64 kbench "$unkernel/test/guest/kbench.c"
