-- SPDX-License-Identifier: MIT
-- Copyright (C) 2026 unkernel contributors

import Wall.Hw
import Wall.Tlb

/-!
The EL1 stub's TLB maintenance, as a specification: the TLBIs the stub issues for the words the host
left in the data page (`Lwk_resume` in `crates/wasmkernel-lane/src/stub.rs`), and what they must
leave of the cache.

The stub's assembly is in the trusted base: nothing here is proven about the machine code. This file
states what the code at `Lwk_resume` does, read from its source, so that the theorems can say what
the host asks for and what the CPU then still holds.
-/

namespace Wall

/-- `c` holds nothing the data-page words ask the stub to remove, for the CPU whose ASID is
`asid`: nothing at all with the VM flag; with the ASID flag, no entry of `asid` but global leaf
entries; and for each listed page, no entry of `asid` for it, global leaf entries aside. -/
def Tlb.Words.Removed (w : Tlb.Words) (asid : Word) (c : Hw.Cache) : Prop :=
  (w.vmFlush = true → c = Hw.Cache.empty) ∧ (w.asidFlush = true → c.NoAsid asid) ∧
    ∀ v ∈ w.pages, c.NoPage asid v

/-- `op.Removed asid c`: `c` holds nothing the operation `op` asks to remove, for the CPU whose ASID
is `asid`: nothing for `none`; for a page list, no entry of `asid` for each page, global leaf
entries aside; for a flush by ASID, no entry of `asid` but global leaf entries; for a flush of the
VM, nothing. -/
def TlbOp.Removed : TlbOp → Word → Hw.Cache → Prop
  | .none, _, _ => True
  | .pages p, a, c => ∀ v ∈ p, c.NoPage a v
  | .asid, a, c => c.NoAsid a
  | .vm, _, c => c = Hw.Cache.empty

namespace Stub

/-- The TLBIs the stub issues before it returns to EL0, for the data-page words `w` and the ASID
`asid` in TTBR0_EL1 (bits 63:48; CPU `i`'s is `Fence.asid i`). It mirrors `Lwk_resume` in
`stub.rs`, which every first run (`Lwk_entry`) and every return after an exit passes through:
`vm_flush` set gives `tlbi vmalle1is`; else `asid_flush` set, or `tlbi_count` above
`MAX_TLBI_PAGES` (`b.hi 4f`), gives `tlbi aside1is` (label 4); else one `tlbi vae1is` per listed
page, in order (the loop at label 2), and none for an empty list (`cbz x1, 3f`). Each `vae1is`
operand is the page's VA[55:12] (`ubfx x4, x4, #12, #44`) with the ASID (`orr x4, x4, x2`). Then
the stub clears the three words and issues `dsb ish` (label 3) before it goes on to EL0.

The only return to EL0 that skips `Lwk_resume` is the WFI and WFE path of `Lwk_el0_sync`, which
takes no exit, so the host has queued nothing since the last pass. The list is built here only, so
a further step at resume is one more element of it. -/
def entry (w : Tlb.Words) (asid : Word) : List Tlbi :=
  if w.vmFlush then [.vmalle1is]
  else if w.asidFlush || decide (Tlb.MAX_PAGES < w.pages.length) then [.aside1is asid]
  else w.pages.map (.vae1is asid)

end Stub

/-- The stub removes everything the data-page words ask it to remove, whatever the page count:
after `Stub.entry w asid`, the cache holds nothing `w` asks to remove for `asid`. -/
theorem stub_entry_covers (w : Tlb.Words) (asid : Word) (c : Hw.Cache) :
    w.Removed asid (Hw.run (Stub.entry w asid) c) := by
  unfold Stub.entry
  split
  · exact ⟨fun _ => rfl, fun _ => Hw.Cache.empty_noAsid asid,
      fun v _ => Hw.Cache.empty_noPage asid v⟩
  · rename_i hvm
    split
    · have h := Hw.aside1is_noAsid asid c
      exact ⟨fun h' => absurd h' hvm, fun _ => h, fun v _ => h.noPage v⟩
    · rename_i ha
      refine ⟨fun h' => absurd h' hvm, fun h' => absurd (by simp [h']) ha, ?_⟩
      exact Hw.run_vae1is_noPage asid w.pages c

/-- Data-page words for two pages of CPU 0 (ASID `Fence.asid 0`, 1): the stub flushes each, and
the leaf entries the CPU held for them are gone; the entry for a third page stays. -/
example :
    Stub.entry (Tlb.words (.pages [0x5000, 0x6000])) (BitVec.ofNat 64 (Fence.asid 0)) =
        [.vae1is 1 0x5000, .vae1is 1 0x6000] ∧
      Hw.run (Stub.entry (Tlb.words (.pages [0x5000, 0x6000])) 1)
          ⟨[⟨1, 5, 3, 0x0060_0000_0000_1f43⟩, ⟨1, 6, 3, 0x0060_0000_0000_2f43⟩,
            ⟨1, 7, 3, 0x0060_0000_0000_3f43⟩], []⟩ =
        ⟨[⟨1, 7, 3, 0x0060_0000_0000_3f43⟩], []⟩ := by
  decide

/-- Words with more than `MAX_PAGES` pages, which `Tlb.words` never gives, make the stub flush by
ASID. -/
example : Stub.entry ⟨false, false, (List.range 33).map (BitVec.ofNat 64 <| · * 4096)⟩ 1 =
    [.aside1is 1] := by
  decide

/-- The stub's flush for an operation of at most `MAX_PAGES` pages removes everything the operation
asks to remove. -/
theorem stub_entry_covers_op (op : TlbOp) (asid : Word) (c : Hw.Cache)
    (hfit : ∀ p, op = .pages p → p.length ≤ Tlb.MAX_PAGES) :
    op.Removed asid (Hw.run (Stub.entry (Tlb.words op) asid) c) := by
  have h := stub_entry_covers (Tlb.words op) asid c
  cases op with
  | none => trivial
  | pages p =>
    have hp : (Tlb.words (.pages p)).pages = p := List.take_of_length_le (hfit p rfl)
    have h3 := h.2.2
    rw [hp] at h3
    exact h3
  | asid => exact h.2.1 rfl
  | vm => exact h.1 rfl

/-- The bound is needed: `Tlb.words` keeps the first `MAX_PAGES` pages of a list. For 33 pages,
32 times page 0 and then page 1, the stub flushes page 0 only, and a leaf entry the CPU holds for
page 1 stays. -/
example :
    ¬ (TlbOp.pages (List.replicate 32 0 ++ [0x1000])).Removed 1
        (Hw.run (Stub.entry (Tlb.words (.pages (List.replicate 32 0 ++ [0x1000]))) 1)
          ⟨[⟨1, 1, 3, 0x0060_0000_0000_2f43⟩], []⟩) := by
  have hops : Stub.entry (Tlb.words (.pages (List.replicate 32 0 ++ [0x1000]))) 1 =
      List.replicate 32 (.vae1is 1 0) := by
    decide +kernel
  have hkeep : ∀ n,
      Hw.run (List.replicate n (.vae1is 1 0)) ⟨[⟨1, 1, 3, 0x0060_0000_0000_2f43⟩], []⟩ =
        ⟨[⟨1, 1, 3, 0x0060_0000_0000_2f43⟩], []⟩ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have h1 : Hw.apply (.vae1is 1 0) ⟨[⟨1, 1, 3, 0x0060_0000_0000_2f43⟩], []⟩ =
          ⟨[⟨1, 1, 3, 0x0060_0000_0000_2f43⟩], []⟩ := by
        decide
      rw [List.replicate_succ, Hw.run_cons, h1, ih]
  rw [hops, hkeep]
  intro h
  have hg := (h 0x1000 (List.mem_append.2 (Or.inr (List.mem_singleton_self _)))).1 _
    (List.mem_singleton_self _) (by decide) rfl
  exact absurd hg (by decide)

end Wall
