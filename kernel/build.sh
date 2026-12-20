#!/usr/bin/env bash
# Build a kernel set that a sums file beside this file describes: unkernel at d972500 plus patches.
#   SET=Q (default; wasmkernel's tests use it): 0001-stop-secondary-cpus-on-their-own-word.patch,
#         checked against SHA256SUMS.
#   SET=R: 0001, then 0002-wasm-run-user-code-on-a-host-cpu-engine.patch,
#         0003-wasm-add-a-vdso.patch and 0004-keep-the-smp-kernels-atomic-fences.patch, checked
#         against SHA256SUMS.R. Each set needs its own WORKDIR.
#
# It fails unless the kernels and initramfs files match the set's sums; alpine.erofs needs Alpine's
# package index from the network and is not compared: it is not reproducible from run to run (its
# image id changes). It builds no toolchain (see README.md).
#
# Usage: [SET=Q|R] kernel/build.sh WORKDIR
# Needs: git, node >= 24.20 (runs js/core/kpatch.ts), the toolchain unkernel's kernel/build.sh
# expects (tools in $TOOLS_BIN, zig at $ZIG_DIR), and a vendor/ the toolchain was built in
# (VENDOR_FROM: an existing checkout's vendor/ folder, which is copied, never linked).
# UNKERNEL_REPO: where to clone unkernel from (default: upstream).
set -euo pipefail

case ${SET:=Q} in
  Q) patches=(0001-stop-secondary-cpus-on-their-own-word.patch) sums=SHA256SUMS ;;
  R)
    patches=(0001-stop-secondary-cpus-on-their-own-word.patch
      0002-wasm-run-user-code-on-a-host-cpu-engine.patch
      0003-wasm-add-a-vdso.patch
      0004-keep-the-smp-kernels-atomic-fences.patch)
    sums=SHA256SUMS.R
    ;;
  *) echo "unknown SET '$SET': Q or R" >&2; exit 2 ;;
esac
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
# In order. A second run finds the patches applied: each builds on the one before, so the last
# that reverses cleanly ends what is applied.
applied=0
for ((i = ${#patches[@]}; i > 0; i--)); do
  if git -C "$src" apply --check -R "$here/patches/${patches[i - 1]}" 2>/dev/null; then
    applied=$i
    break
  fi
done
for ((i = 0; i < ${#patches[@]}; i++)); do
  if [ "$i" -lt "$applied" ]; then
    echo "the patch ${patches[i]} is already applied in $src"
  else
    git -C "$src" apply "$here/patches/${patches[i]}"
  fi
done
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
if ! grep -v ' alpine.erofs$' "$here/$sums" | sha256sum -c -; then
  echo "the kernels differ from $here/$sums: the sums file lists another set" >&2
  exit 1
fi
