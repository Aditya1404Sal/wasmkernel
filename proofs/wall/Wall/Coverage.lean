-- SPDX-License-Identifier: MIT
-- Copyright (C) 2026 unkernel contributors

import Wall.PoolInv
import Wall.Stub

/-!
Coverage: every change of the shadow that removes or changes a valid entry queues a TLB operation
that covers it, and `merge` and `tlb_words` only ever widen an operation.

What the CPU may hold for the shadow is what its walks read: the tables on each address's path
(`State.tableAt`, the walk-cache entries) and the leaf at its end (`State.leafOf`, the leaf
entries). A fill only adds to them, except for the leaf of the page it maps, which it reports as
`upgraded`, and except when it drops the tree (a flush by ASID pending) or re-levels the pool (a
flush of the VM pending). A range clear removes leaves only and returns the pages it cleared, or a
flush by ASID for more than `TLBI_PAGES`. A clear of the whole tree changes nothing or returns a
flush by ASID.
-/

namespace Wall

open Shadow

/-- `op` takes away what the TLBs may hold for `va`'s page: a flush of the VM or of the ASID, or a
page list that holds `va`'s page. -/
def TlbOp.Covers : TlbOp → Word → Prop
  | .none, _ => False
  | .pages ps, va => va &&& ~~~(Lane.PAGE - 1) ∈ ps
  | .asid, _ => True
  | .vm, _ => True

/-- A fill keeps every walk and leaf of the shadow but the leaf of the page it reports as
`upgraded`, unless it dropped the tree or re-levelled the pool; and then the operation it leaves
pending is a flush by ASID, or of the whole VM after a re-level. -/
theorem coverage_fill {len : Word} {s s' : State} {r : Fill} (mem : Word → Option Word)
    (pgd va : Word) (a : Access) (hinv : Shadow.Inv len s)
    (hf : Shadow.fill mem len pgd va a s = (s', r)) :
    (∀ va' d, s.leafOf va' = some d →
      s'.leafOf va' = some d ∨ r = .upgraded (va' &&& ~~~(Lane.PAGE - 1)) ∨
        s'.dropped = true ∨ s'.relevelled = true) ∧
    (∀ va' n p, n ≤ ROOT → s.tableAt va' n = some p →
      s'.tableAt va' n = some p ∨ s'.dropped = true ∨ s'.relevelled = true) ∧
    (s.dropped = true → s'.dropped = true) ∧ (s.relevelled = true → s'.relevelled = true) ∧
    (s'.dropped = true → (Shadow.takePending s').2 = .asid ∨ (Shadow.takePending s').2 = .vm) ∧
    (s'.relevelled = true → (Shadow.takePending s').2 = .vm) := by
  have h := fill_spec mem pgd va a hinv hf
  refine ⟨h.2.2.2.2.2.2.2.2, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, fun hd => ?_,
    fun hr => ?_⟩
  · by_cases hr : s'.relevelled = true
    · right
      simp [Shadow.takePending, hr]
    · left
      simp [Shadow.takePending, hr, hd]
  · simp [Shadow.takePending, hr]

example : (Shadow.fill (fun _ => none) 0x10000 0 0x1000 .read
      (Shadow.new 4 0x4000_0000)).1.relevelled = true →
    (Shadow.takePending
      (Shadow.fill (fun _ => none) 0x10000 0 0x1000 .read (Shadow.new 4 0x4000_0000)).1).2 = .vm :=
  (coverage_fill _ _ _ _ inv_new_four (Prod.eta _).symm).2.2.2.2.2

/-- A range clear changes no table of any walk, removes leaves only, and returns an operation that
covers each leaf it removed. -/
theorem coverage_clearRange {len : Word} {s s' : State} {op : TlbOp} (b e : Word)
    (hinv : Shadow.Inv len s) (hc : Shadow.clearRange b e s = (s', op)) :
    (∀ va' d, s.leafOf va' = some d → s'.leafOf va' = some d ∨ op.Covers va') ∧
    (∀ va' n, n ≤ ROOT → s'.tableAt va' n = s.tableAt va' n) ∧
    s'.dropped = s.dropped ∧ s'.relevelled = s.relevelled := by
  obtain ⟨-, hpo, -, -, htab, hleaf⟩ := clearRange_spec b e hinv hc
  refine ⟨fun va' d hd => ?_, htab, hpo.2.2.2.2.2.1, hpo.2.2.2.2.2.2⟩
  rcases hleaf va' d hd with h | ⟨ps, rfl, hm⟩ | rfl
  · exact Or.inl h
  · exact Or.inr hm
  · exact Or.inr trivial

example : ∀ va' n, n ≤ ROOT →
    (Shadow.clearRange 0 0x2000 (Shadow.new 4 0x4000_0000)).1.tableAt va' n =
      (Shadow.new 4 0x4000_0000).tableAt va' n :=
  (coverage_clearRange 0 0x2000 inv_new_four (Prod.eta _).symm).2.1

/-- A clear of the whole tree changes nothing, or returns a flush by ASID. -/
theorem coverage_clearAll {len : Word} {s s' : State} {op : TlbOp} (hinv : Shadow.Inv len s)
    (hc : Shadow.clearAll s = (s', op)) :
    (∀ va' d, s.leafOf va' = some d → s'.leafOf va' = some d ∨ op.Covers va') ∧
    (∀ va' n p, n ≤ ROOT → s.tableAt va' n = some p → s'.tableAt va' n = some p ∨ op = .asid) ∧
    s'.dropped = s.dropped ∧ s'.relevelled = s.relevelled := by
  have h1 : s' = (clearAll s).1 := by rw [hc]
  have h2 : op = (clearAll s).2 := by rw [hc]
  subst h1 h2
  obtain ⟨-, -, -, -, -, -, hdr, hrl, -, hcase⟩ := clearAll_spec hinv.core
  refine ⟨fun va' d hd => ?_, fun va' n p _ h => ?_, hdr, hrl⟩
  · rcases hcase with ⟨-, he⟩ | ⟨ha, -⟩
    · rw [he]
      exact Or.inl hd
    · rw [ha]
      exact Or.inr trivial
  · rcases hcase with ⟨-, he⟩ | ⟨ha, -⟩
    · rw [he]
      exact Or.inl h
    · exact Or.inr ha

example : (Shadow.clearAll (Shadow.new 4 0x4000_0000)).1.dropped = false :=
  (coverage_clearAll inv_new_four (Prod.eta _).symm).2.2.1

theorem TlbOp.removed_of_empty (op : TlbOp) (asid : Word) : op.Removed asid Hw.Cache.empty := by
  cases op with
  | none => trivial
  | pages p =>
    intro v _
    exact Hw.Cache.empty_noPage asid v
  | asid => exact Hw.Cache.empty_noAsid asid
  | vm => rfl

theorem TlbOp.removed_of_noAsid {op : TlbOp} (h : op ≠ .vm) {asid : Word} {c : Hw.Cache}
    (hc : c.NoAsid asid) : op.Removed asid c := by
  cases op with
  | none => trivial
  | pages p =>
    intro v _
    exact hc.noPage v
  | asid => exact hc
  | vm => exact absurd rfl h

theorem Tlb.merge_pages (p q : List Word) :
    Tlb.merge (.pages p) (.pages q) =
      if (p ++ q).length > Tlb.MAX_PAGES then .asid else .pages (p ++ q) := rfl

/-- `merge` only widens: the merged operation covers each page either one covers, and removing
what it asks removes what each asks. -/
theorem merge_widens (a b : TlbOp) :
    (∀ va, a.Covers va ∨ b.Covers va → (Tlb.merge a b).Covers va) ∧
    ∀ asid c, (Tlb.merge a b).Removed asid c → a.Removed asid c ∧ b.Removed asid c := by
  have hvm : ∀ asid c, TlbOp.vm.Removed asid c → ∀ x : TlbOp, x.Removed asid c := by
    intro asid c h x
    have h' : c = Hw.Cache.empty := h
    subst h'
    exact TlbOp.removed_of_empty x asid
  have has : ∀ asid c, TlbOp.asid.Removed asid c → ∀ x : TlbOp, x ≠ .vm → x.Removed asid c :=
    fun _ _ h _ hx => TlbOp.removed_of_noAsid hx h
  have pv : ∀ q, TlbOp.pages q ≠ .vm := fun _ h => by cases h
  cases a with
  | none => exact ⟨fun _ h => h.elim False.elim id, fun _ _ h => ⟨trivial, h⟩⟩
  | vm =>
    have e : Tlb.merge .vm b = .vm := by cases b <;> rfl
    rw [e]
    exact ⟨fun _ _ => trivial, fun asid c h => ⟨h, hvm asid c h b⟩⟩
  | asid =>
    cases b with
    | none => exact ⟨fun _ h => h.elim id False.elim, fun _ _ h => ⟨h, trivial⟩⟩
    | vm => exact ⟨fun _ _ => trivial, fun asid c h => ⟨hvm asid c h _, h⟩⟩
    | asid => exact ⟨fun _ _ => trivial, fun _ _ h => ⟨h, h⟩⟩
    | pages q => exact ⟨fun _ _ => trivial, fun asid c h => ⟨h, has asid c h _ (pv _)⟩⟩
  | pages p =>
    cases b with
    | none => exact ⟨fun _ h => h.elim id False.elim, fun _ _ h => ⟨h, trivial⟩⟩
    | vm => exact ⟨fun _ _ => trivial, fun asid c h => ⟨hvm asid c h _, h⟩⟩
    | asid => exact ⟨fun _ _ => trivial, fun asid c h => ⟨has asid c h _ (pv _), h⟩⟩
    | pages q =>
      rw [Tlb.merge_pages]
      split
      · exact ⟨fun _ _ => trivial,
          fun asid c h => ⟨has asid c h _ (pv _), has asid c h _ (pv _)⟩⟩
      · refine ⟨fun va h => ?_, fun asid c h => ⟨fun v hv => h v (List.mem_append_left _ hv),
          fun v hv => h v (List.mem_append_right _ hv)⟩⟩
        show _ ∈ p ++ q
        rcases h with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ h

example : (Tlb.merge (.pages [0x1000]) (.pages [0x2000])).Covers 0x2abc :=
  (merge_widens _ _).1 _
    (Or.inr (show (0x2abc : Word) &&& ~~~(Lane.PAGE - 1) ∈ [0x2000] by decide))

/-- `tlb_words` only widens: removing what the words ask removes what the operation asks, and a
page list longer than `MAX_PAGES` becomes a flush by ASID. -/
theorem words_widens :
    (∀ op asid c, (Tlb.words op).Removed asid c → op.Removed asid c) ∧
    ∀ p : List Word, Tlb.MAX_PAGES < p.length → Tlb.words (.pages p) = ⟨false, true, []⟩ := by
  refine ⟨fun op asid c h => ?_, fun p hp => ite_eq_left hp⟩
  cases op with
  | none => trivial
  | pages p =>
    by_cases hp : p.length > Tlb.MAX_PAGES
    · have hw : Tlb.words (.pages p) = ⟨false, true, []⟩ := ite_eq_left hp
      rw [hw] at h
      intro v _
      exact (h.2.1 rfl).noPage v
    · have hw : Tlb.words (.pages p) = ⟨false, false, p⟩ := ite_eq_right hp
      rw [hw] at h
      exact h.2.2
  | asid => exact h.2.1 rfl
  | vm => exact h.1 rfl

example : Tlb.words (.pages ((List.range 33).map (BitVec.ofNat 64 <| · * 4096))) =
    ⟨false, true, []⟩ :=
  words_widens.2 _ (by decide)

end Wall
