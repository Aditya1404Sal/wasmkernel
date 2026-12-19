-- SPDX-License-Identifier: MIT
-- Copyright (C) 2026 unkernel contributors

import Wall.Kwemu

/-!
The lane's reading of the kernel's tables and the shadow leaf it builds: `leaf_entry`, `kernel_leaf`,
`leaf_attr`, `walk`, `judge` and `Walk::allows` in `crates/wasmkernel-lane/src/shadow.rs`, with its
`pte` and `desc` constants. The lane reads memory through `GuestView::load_u64`
(`crates/wasmkernel-lane/src/guestmem.rs`), which reads only 8-aligned words inside the memory.
-/

namespace Wall.Lane

/-! Sv48 PTE bits (`mod pte`). -/

namespace Pte
def V : Word := 1 <<< 0
def R : Word := 1 <<< 1
def W : Word := 1 <<< 2
def X : Word := 1 <<< 3
def U : Word := 1 <<< 4
def A : Word := 1 <<< 6
def D : Word := 1 <<< 7
def PPN_MASK : Word := (1 <<< 44) - 1
end Pte

/-! arm64 stage 1 descriptor bits, 4 KiB granule (`mod desc`). -/

def VALID : Word := 1
def TYPE : Word := 0b11
def ATTR_NORMAL : Word := 0
def AP_EL1_ONLY : Word := 0
def AP_EL0_RW : Word := 0b01 <<< 6
def AP_EL0_RO : Word := 0b11 <<< 6
/-- `AP_MASK`. -/
def AP : Word := 0b11 <<< 6
def SH_INNER : Word := 0b11 <<< 8
def AF : Word := 1 <<< 10
def NG : Word := 1 <<< 11
def PXN : Word := 1 <<< 53
def UXN : Word := 1 <<< 54
/-- Output address, bits 12-47. -/
def OA : Word := ((1 <<< 48) - 1) &&& ~~~0xfff
/-- What every shadow leaf carries besides its address, AP and UXN. -/
def LEAF : Word := TYPE ||| ATTR_NORMAL ||| SH_INNER ||| AF ||| NG ||| PXN

def PAGE : Word := 4096

/-- What the kernel's tables give a virtual address: a leaf the shadow may map, or nothing. -/
inductive Walk
  | leaf (pa : Word) (r w x d : Bool)
  | fault
  deriving DecidableEq, Repr

/-- `Walk::allows`: whether kwemu lets `a` through this leaf (a write needs D). -/
def Walk.allows : Walk → Access → Bool
  | .leaf _ r _ _ _, .read => r
  | .leaf _ _ w _ d, .write => w && d
  | .leaf _ _ _ x _, .exec => x
  | .fault, _ => false

/-- `u64::checked_add`. -/
def checkedAdd (a b : Word) : Option Word :=
  if a + b < a then none else some (a + b)

/-- `GuestView::load_u64`, on a memory whose `mem a` is the word at byte address `a` when the 8 bytes
lie inside: only 8-aligned words. -/
def load (mem : Word → Option Word) (a : Word) : Option Word :=
  if a &&& 7 == 0 then mem a else none

def index (va : Word) (level : Nat) : Word :=
  (va >>> (12 + 9 * level)) &&& 511

def ptePa (e : Word) : Word :=
  ((e >>> 10) &&& Pte.PPN_MASK) <<< 12

/-- The levels of `leaf_entry` from `table` at `level`, the root being 3. -/
def leafEntryFrom (mem : Word → Option Word) (va : Word) : Nat → Word → Option (Word × Word)
  | 0, table => do
    let e ← load mem (← checkedAdd table (index va 0 * 8))
    return (table, e)
  | l + 1, table => do
    let e ← load mem (← checkedAdd table (index va (l + 1) * 8))
    -- Invalid, or a leaf above the last level (no huge pages).
    if e &&& Pte.V == 0 || e &&& (Pte.R ||| Pte.W ||| Pte.X) != 0 then none
    else leafEntryFrom mem va l (ptePa e)

/-- `leaf_entry`: the leaf table and the last-level entry for `va`, or none if the walk stops above
them. -/
def leafEntry (mem : Word → Option Word) (pgd va : Word) : Option (Word × Word) :=
  if va >>> 48 != 0 then none else leafEntryFrom mem va 3 pgd

/-- `kernel_leaf`: kwemu's rules for a last-level entry, and the shadow's: the page lies wholly
inside the memory of `len` bytes. -/
def kernelLeaf (len e : Word) : Walk :=
  let r := e &&& Pte.R != 0
  let w := e &&& Pte.W != 0
  let x := e &&& Pte.X != 0
  let pa := ptePa e
  let vua := Pte.V ||| Pte.U ||| Pte.A
  -- R = W = X = 0 would point below the last level; W without R is reserved.
  let ok := e &&& vua == vua && (r || x) && !(w && !r) && (checkedAdd pa PAGE).any (· ≤ len)
  if ok then .leaf pa r w x (e &&& Pte.D != 0) else .fault

/-- `leaf_attr`: the shadow leaf descriptor for `w`, its output address with the shadow's rights
and attributes. -/
def leafAttr : Walk → Option Word
  | .fault => none
  | .leaf pa r w x d =>
    if pa &&& ~~~OA != 0 || (w && !r) || !(r || x) then none
    else
      let ap := if w && d then AP_EL0_RW else if r then AP_EL0_RO else AP_EL1_ONLY
      let xn := if x then 0 else UXN
      some (pa ||| ap ||| xn ||| LEAF)

/-- `walk`: what the kernel's tables at `pgd` give `va`. -/
def walk (mem : Word → Option Word) (len pgd va : Word) : Walk :=
  match leafEntry mem pgd va with
  | none => .fault
  | some (_, e) => kernelLeaf len e

/-- `judge`, check mode's: true if `d` grants nothing past `w`. It decodes `d` with its own bit
names, apart from `leafAttr`. -/
def judge (d : Word) (w : Walk) : Bool :=
  let valid : Word := 1
  let ap1 : Word := 1 <<< 6
  let ap2 : Word := 1 <<< 7
  let uxn : Word := 1 <<< 54
  if d &&& valid == 0 then true
  else
    match w with
    | .fault => false
    | .leaf pa .. =>
      let read := d &&& ap1 != 0
      let write := read && d &&& ap2 == 0
      let exec := d &&& uxn == 0
      d &&& OA == pa
        && d &&& ~~~(OA ||| ap1 ||| ap2 ||| uxn) == LEAF
        && (!read || w.allows .read)
        && (!write || w.allows .write)
        && (!exec || w.allows .exec)

end Wall.Lane
