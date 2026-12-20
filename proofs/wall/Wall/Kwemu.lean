-- SPDX-License-Identifier: MIT
-- Copyright (C) 2026 unkernel contributors

import Wall.Basic

/-!
kwemu's page-table walk and access rules: `Cpu.translate` in unkernel's `src/emu/kwemu.zig` at commit
d972500 (lines 576-625), the reference for what the kernel's tables give an address.

kwemu reads the tables straight out of the wasm memory at `phys_base +% table +% idx * 8`, with a
wrapping add and an unaligned 8-byte load. In the model a load traps exactly when its 8 bytes leave
the memory, as in the wasm64 build of the kernel. wasmkernel runs the lowered build (unkernel's
`kernel/build.sh lower`, Binaryen's `--memory64-lowering`), which wraps memory addresses to 32 bits:
there a load at 2^32 or above may read the memory at its address modulo 2^32 instead of trapping.
Below 2^32 the two agree. So `.trap` stands for a read that leaves the memory; the lane refuses such
a walk either way, and agreement with kwemu is claimed only for reads inside the memory.

Assumption: `phys_base = 0`. The kernel sets it so, and the lane relies on it: the lane maps physical
address `pa` at wasm address `pa` and never reads `phys_base`.
-/

namespace Wall

/-- The kind of an access: a load, a store or an instruction fetch. -/
inductive Access
  | read
  | write
  | exec
  deriving DecidableEq, Repr

/-- The memory both walks read: `len` bytes from address 0, where `word a` is the little-endian word
at byte address `a`, any alignment. `none` where the 8 bytes from `a` leave the memory. -/
def memOf (len : Word) (word : Word → Word) (a : Word) : Option Word :=
  if a.toNat + 8 ≤ len.toNat then some (word a) else none

namespace Kwemu

/-! Sv48 PTE bits (`pte_*` and `ppn_mask` in kwemu.zig). -/

def V : Word := 1 <<< 0
def R : Word := 1 <<< 1
def W : Word := 1 <<< 2
def X : Word := 1 <<< 3
def U : Word := 1 <<< 4
def A : Word := 1 <<< 6
def D : Word := 1 <<< 7
def ppnMask : Word := (1 <<< 44) - 1

/-- The physical address a PTE points at: `((e >> 10) & ppn_mask) << page_shift`. -/
def pa (e : Word) : Word := ((e >>> 10) &&& ppnMask) <<< 12

/-- Whether a leaf PTE lets access `a` through: the bits `need` names, and W without R is
reserved. -/
def allows (e : Word) (a : Access) : Bool :=
  let need : Word := match a with
    | .read => R ||| U ||| A
    | .write => W ||| U ||| A ||| D
    | .exec => X ||| U ||| A
  e &&& need == need && e &&& (W ||| R) != W

/-- What a walk ends in: a leaf PTE, a page fault, or a trap: a load that left the memory. -/
inductive Walk
  | leaf (e : Word)
  | fault
  | trap
  deriving DecidableEq, Repr

/-- The walk from the table at `table` at `level` (3 is the root, 0 the last level). -/
def walkFrom (mem : Word → Option Word) (va : Word) : Nat → Word → Walk
  | level, table =>
    match mem (table + ((va >>> (12 + 9 * level)) &&& 511) * 8) with
    | none => .trap
    | some e =>
      if e &&& V == 0 then .fault
      else if e &&& (R ||| W ||| X) != 0 then
        -- No superpages.
        if level != 0 then .fault else .leaf e
      else
        match level with
        | 0 => .fault
        | l + 1 => walkFrom mem va l (pa e)

/-- `translate`'s walk for `va` from the root table at `pgd`: user addresses are below 2^48. -/
def walk (mem : Word → Option Word) (pgd va : Word) : Walk :=
  if va >>> 48 != 0 then .fault else walkFrom mem va 3 pgd

end Kwemu

end Wall
