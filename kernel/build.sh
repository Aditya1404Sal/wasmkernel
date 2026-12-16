#!/usr/bin/env bash
# Build the kernel set that wasmkernel's tests and the SHA256SUMS beside this file describe:
# unkernel at d972500 plus 0001-stop-secondary-cpus-on-their-own-word.patch.
#
# It fails unless the kernels and initramfs files match SHA256SUMS; alpine.erofs needs Alpine's
# package index from the network and is not compared: it is not reproducible from run to run (its
# image id changes). It builds no toolchain (see README.md).
#
# Usage: kernel/build.sh WORKDIR
# Needs: git, node >= 24.20 (runs js/core/kpatch.ts), the toolchain unkernel's kernel/build.sh
# expects (tools in $TOOLS_BIN, zig at $ZIG_DIR), and a vendor/ the toolchain was built in
# (VENDOR_FROM: an existing checkout's vendor/ folder, which is copied, never linked).
# UNKERNEL_REPO: where to clone unkernel from (default: upstream).
set -euo pipefail

work=${1:?usage: kernel/build.sh WORKDIR}
repo=${UNKERNEL_REPO:-https://github.com/pithings/unkernel}
base=d972500
here=$(cd "$(dirname "$0")" && pwd)
TOOLS_BIN=${TOOLS_BIN:-$HOME/unkernel-up-tools/bin}
ZIG_DIR=${ZIG_DIR:-/opt/zig}

mkdir -p "$work"
src=$work/unkernel
[ -d "$src/.git" ] || git clone "$repo" "$src"
git -C "$src" checkout --detach "$base"
patch=$here/patches/0001-stop-secondary-cpus-on-their-own-word.patch
# A second run finds the patch in the tree already.
if git -C "$src" apply --check -R "$patch" 2>/dev/null; then
  echo "the patch is already applied in $src"
else
  git -C "$src" apply "$patch"
fi
# A copy: a branch renamed in vendor/ must not move another checkout's.
if [ -n "${VENDOR_FROM:-}" ] && [ ! -e "$src/vendor" ]; then
  cp -a --reflink=auto "$VENDOR_FROM" "$src/vendor"
  # unkernel's build never re-applies the series to an existing branch: move the copied one aside.
  k=$src/vendor/src/linux-wasm-kernel
  if [ -e "$k/.git" ] && git -C "$k" rev-parse -q --verify refs/heads/kw-arm64-user >/dev/null; then
    git -C "$k" branch -M kw-arm64-user kw-arm64-user-copied
    echo "renamed kw-arm64-user to kw-arm64-user-copied in the copied $k"
  fi
fi

cd "$src"
export PATH=$TOOLS_BIN:$ZIG_DIR:$PATH ZIG=$ZIG_DIR/zig
kernel/build.sh kernel
# The tree unkernel compiled, clean, must export to this checkout's series, the patched one included.
ktree=${KSRC:-vendor/src/linux-wasm-kernel}
git -C "$ktree" rev-parse --git-dir >/dev/null 2>&1 || { echo "the kernel tree $ktree is not a git checkout" >&2; exit 1; }
out=$(git -C "$ktree" status --porcelain) || { echo "git status failed in the kernel tree $ktree" >&2; exit 1; }
[ -z "$out" ] || { echo "the kernel tree $ktree has uncommitted or untracked files" >&2; exit 1; }
kernel/tools/export-patches.sh --check "$ktree" \
  "$(sed -n 's/^LINUX_BASE=//p' kernel/build.sh)..HEAD" kernel/patches/linux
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
if ! grep -v ' alpine.erofs$' "$here/SHA256SUMS" | sha256sum -c -; then
  echo "the kernels differ from $here/SHA256SUMS: the sums file lists another set" >&2
  exit 1
fi
