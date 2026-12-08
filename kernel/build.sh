#!/usr/bin/env bash
# Build the kernel set that wasmkernel's tests and the SHA256SUMS beside this file describe:
# unkernel at 17d2448 plus 0001-stop-secondary-cpus-on-their-own-word.patch.
#
# Not run from this repo yet. The set in SHA256SUMS was built by these steps on 2026-12-08,
# in an existing unkernel checkout on aarch64 Linux (OrbStack) whose toolchain was already
# built: this script does not build it (no `kernel/build.sh toolchain`).
#
# Usage: kernel/build.sh WORKDIR
# Needs: git, node 24 (runs js/core/kpatch.ts), the toolchain unkernel's kernel/build.sh
# expects (tools in $TOOLS_BIN, zig at $ZIG_DIR), and a vendor/ the toolchain was built in
# (set VENDOR_FROM to an existing checkout's vendor/ folder to link it).
# UNKERNEL_REPO: where to clone unkernel from (default: upstream).
set -euo pipefail

work=${1:?usage: kernel/build.sh WORKDIR}
repo=${UNKERNEL_REPO:-https://github.com/pithings/unkernel}
base=17d2448
here=$(cd "$(dirname "$0")" && pwd)
TOOLS_BIN=${TOOLS_BIN:-$HOME/unkernel-up-tools/bin}
ZIG_DIR=${ZIG_DIR:-/opt/zig}

mkdir -p "$work"
src=$work/unkernel
[ -d "$src/.git" ] || git clone "$repo" "$src"
git -C "$src" checkout --detach "$base"
git -C "$src" apply "$here/patches/0001-stop-secondary-cpus-on-their-own-word.patch"
if [ -n "${VENDOR_FROM:-}" ] && [ ! -e "$src/vendor" ]; then ln -s "$VENDOR_FROM" "$src/vendor"; fi

cd "$src"
export PATH=$TOOLS_BIN:$ZIG_DIR:$PATH ZIG=$ZIG_DIR/zig
kernel/build.sh kernel
kernel/build.sh smp
KW_SMP=1 KW_RELEASE=1 kernel/build.sh base
guest/build.sh distro alpine

out=$work/set
mkdir -p "$out/bundle" "$out/initramfs"
b=vendor/build
cp "$b/bundle/unkernel.wasm" "$out/bundle/"
cp "$b/initramfs/base.cpio" "$b/initramfs/base-test.cpio" "$out/initramfs/"
cp "$b/distro/alpine.erofs" "$out/"
# smp.wasm is the SMP kernel the bundle's patch derives, as the Node CLI does.
node --input-type=module -e '
import { readFileSync, writeFileSync } from "node:fs";
const { smpKernelFromBundle } = await import(process.argv[1] + "/js/core/kpatch.ts");
const smp = await smpKernelFromBundle(readFileSync(process.argv[2]));
if (!smp) { console.error("no SMP patch in bundle"); process.exit(2); }
writeFileSync(process.argv[3], smp);
' "$src" "$out/bundle/unkernel.wasm" "$out/smp.wasm"

cd "$out"
sha256sum bundle/unkernel.wasm initramfs/base.cpio initramfs/base-test.cpio smp.wasm alpine.erofs | tee SHA256SUMS.built
echo "set: $out"
echo "compare: diff $out/SHA256SUMS.built $here/SHA256SUMS"
