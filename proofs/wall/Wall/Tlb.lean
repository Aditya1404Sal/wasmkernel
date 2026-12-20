-- SPDX-License-Identifier: MIT
-- Copyright (C) 2026 unkernel contributors

import Wall.Basic

/-!
The TLB operations a change of the shadow queues for the stub, and what the host writes into the
data page for one: `TlbOp`, `merge`, `TlbWords` and `tlb_words` in
`crates/wasmkernel-lane/src/shadow.rs`, with `MAX_TLBI_PAGES` from `layout.rs`.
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

end Tlb

end Wall
