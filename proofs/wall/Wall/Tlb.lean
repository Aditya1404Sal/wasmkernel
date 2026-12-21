-- SPDX-License-Identifier: MIT
-- Copyright (C) 2026 unkernel contributors

import Wall.Basic

/-!
The TLB operations a change of the shadow queues for the stub, what the host writes into the data
page for one, and how the host reads back orders left in it: `TlbOp`, `merge`, `TlbWords`,
`tlb_words` and `left_op` in `crates/wasmkernel-lane/src/shadow.rs`, with `MAX_TLBI_PAGES` from
`layout.rs`.
-/

namespace Wall

/-- `TlbOp`: the TLB operation a change of the shadow needs before the next return to EL0. -/
inductive TlbOp
  | none
  /-- TLBI VAE1IS for each page, by virtual address. -/
  | pages (vs : List Word)
  /-- TLBI ASIDE1IS. -/
  | asid
  /-- TLBI VMALLE1IS: every entry of the VM, global ones too. -/
  | vm
  deriving DecidableEq, Repr, Inhabited

namespace Tlb

/-- `MAX_TLBI_PAGES`: the pages the stub flushes one by one. -/
def MAX_PAGES : Nat := 32

/-- `merge`: operations owed to the stub, merged as vm > asid > pages; two page lists are
appended in order, and more than `MAX_PAGES` pages become one flush by ASID. -/
def merge : TlbOp → TlbOp → TlbOp
  | .none, x => x
  | x, .none => x
  | .vm, _ => .vm
  | _, .vm => .vm
  | .asid, _ => .asid
  | _, .asid => .asid
  | .pages p, .pages q => if (p ++ q).length > MAX_PAGES then .asid else .pages (p ++ q)

/-- `TlbWords`: the data page's `vm_flush` and `asid_flush` flags and its page list
(`tlbi_count` is the list's length). -/
structure Words where
  vmFlush : Bool
  asidFlush : Bool
  pages : List Word
  deriving DecidableEq, Repr

/-- `tlb_words`: the words `prepare_entry` writes for an operation; a page list longer than
`MAX_PAGES` becomes a flush by ASID, as in `merge`. -/
def words : TlbOp → Words
  | .none => ⟨false, false, []⟩
  | .vm => ⟨true, false, []⟩
  | .asid => ⟨false, true, []⟩
  | .pages p => if p.length > MAX_PAGES then ⟨false, true, []⟩ else ⟨false, false, p⟩

/-- The data page's TLB order words as the stub and `orders_left` read them: the `vm_flush` and
`asid_flush` words, `tlbi_count`, and the `MAX_PAGES` slots of `tlbi_pages`, as 64-bit words. -/
structure Raw where
  vm : Word
  asid : Word
  count : Word
  slots : List Word
  deriving DecidableEq, Repr

/-- `left_op` in `shadow.rs` (`orders_left` in vcpu.rs reads the data page through it): the
operation raw words ask for. A flag is set when its word is not zero, as the stub's `cbz` and
`cbnz` read it; the VM flag first, then the ASID flag or a count above `MAX_PAGES` (the stub's
`b.hi`), then no operation for a count of 0, else the first `count` slots. -/
def ofWords (r : Raw) : TlbOp :=
  if r.vm ≠ 0 then .vm
  else if r.asid ≠ 0 ∨ MAX_PAGES < r.count.toNat then .asid
  else if r.count = 0 then .none
  else .pages (r.slots.take r.count.toNat)

/-- The raw words `prepare_entry` leaves for `w` over slots that held `old`: each flag 1 or 0, the
count, the pages in the first slots, the later slots as they were. -/
def Words.raw (w : Words) (old : List Word) : Raw :=
  ⟨if w.vmFlush then 1 else 0, if w.asidFlush then 1 else 0, BitVec.ofNat 64 w.pages.length,
    w.pages ++ old.drop w.pages.length⟩

end Tlb

end Wall
