-- SPDX-License-Identifier: MIT
-- Copyright (C) 2026 unkernel contributors

import Wall.PoolInv

/-!
Walks of the CPU over the shadow pool. `State.image` is the pool as the CPU's walker reads it:
page `p`'s entry `i` at IPA `poolIpa + p * 4096 + i * 8`. A walk (`Hw.Walks`) that starts at the
root (TTBR0's BADDR, the pool's page 0), or at any pool page with a level, stays on pool pages
whose level is the walk's level, reads their words, and ends in no block, no Contiguous and no
global leaf; every leaf it ends in is a page descriptor inside the memory (`walks_in_pool`,
`walks_from_root`). The same holds after a fill, a re-levelling fill too, for a walk that starts at
a page with its level before the fill (`fill_old_walks`), and across the range clears and clears of
the whole tree after that fill (`clears_old_walks`). A second fill before the flush of the VM a
re-level queues can write the pages that lost their level; nothing here covers that.

Levels: the walk's are Arm's (`k`, root 0), the pool's are the shadow's (`ROOT - k`).
-/

namespace Wall.Shadow

/-- The pool as the CPU reads it: the 8-aligned word at `poolIpa + p * 4096 + i * 8` is entry `i` of
pool page `p`; any other address is not in the pool. -/
def State.image (s : State) (a : Word) : Option Word :=
  if s.poolIpa ≤ a ∧ (a - s.poolIpa).toNat < s.pages * 4096 ∧ a &&& 7 = 0 then
    some (s.load ((a - s.poolIpa).toNat / 4096) ((a - s.poolIpa).toNat % 4096 / 8))
  else none

theorem hw_index_lt (va : Word) (k : Nat) : (Hw.index va k).toNat < ENTRIES := by
  unfold Hw.index
  rw [BitVec.toNat_and]
  have h511 : (511 : Word).toNat = 2 ^ 9 - 1 := rfl
  rw [h511, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

/-- The walker's read in the table at the address of pool page `p` gives `p`'s word. -/
theorem image_read {s : State} (h : s.Shape) {t : Word} {p : Nat} (hp : p < s.pages)
    (ht : t.toNat = s.poolIpa.toNat + p * 4096) (va : Word) (k : Nat) :
    Hw.read s.image va k t = some (s.load p (Hw.index va k).toNat) := by
  unfold Hw.read State.image
  have hi := hw_index_lt va k
  simp only [ENTRIES] at hi
  have hend := h.ipaEnd
  have h48 : (2 : Nat) ^ 48 = 281474976710656 := rfl
  have hal : s.poolIpa.toNat % 4096 = 0 := by
    have hn : (s.poolIpa &&& 0xfff).toNat = 0 := by rw [h.ipaAligned]; rfl
    have h4095 : (0xfff : Word).toNat = 2 ^ 12 - 1 := rfl
    rw [BitVec.toNat_and, h4095, Nat.and_two_pow_sub_one_eq_mod] at hn
    exact hn
  generalize hI : Hw.index va k = I at hi ⊢
  have ha : (t + I * 8).toNat = s.poolIpa.toNat + p * 4096 + I.toNat * 8 := by
    have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
    have h1 : I.toNat * 8 < 2 ^ 64 := by omega
    have h2 : s.poolIpa.toNat + p * 4096 + I.toNat * 8 < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_mul, show (8 : Word).toNat = 8 from rfl, ht,
      Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
  have hle : s.poolIpa ≤ t + I * 8 := by
    rw [BitVec.le_def, ha]
    omega
  have hsub : (t + I * 8 - s.poolIpa).toNat = p * 4096 + I.toNat * 8 := by
    rw [BitVec.toNat_sub_of_le hle, ha]
    omega
  have h7 : (t + I * 8) &&& 7 = 0 := by
    apply BitVec.eq_of_toNat_eq
    have h7' : (7 : Word).toNat = 2 ^ 3 - 1 := rfl
    rw [BitVec.toNat_and, h7', Nat.and_two_pow_sub_one_eq_mod, ha]
    show (s.poolIpa.toNat + p * 4096 + I.toNat * 8) % 8 = 0
    omega
  have hc : s.poolIpa ≤ t + I * 8 ∧ (t + I * 8 - s.poolIpa).toNat < s.pages * 4096 ∧
      (t + I * 8) &&& 7 = 0 := ⟨hle, by rw [hsub]; omega, h7⟩
  rw [ite_eq_left hc, hsub]
  congr 2 <;> omega

/-- `L` is a level relation under which the pool is safe to walk: each page with an `L` level is a
pool page, and each of its words, read with Arm's rules at Arm level `ROOT - level`, is a table
descriptor of a pool page with the next `L` level at exactly that page's address, or a page
descriptor at the last level that is not global, has no Contiguous bit and lies inside the memory
of `len` bytes, or invalid for the walk. -/
def WalkSafe (len : Word) (s : State) (L : Nat → Nat → Prop) : Prop :=
  ∀ p level, L p level → p < s.pages ∧ level ≤ ROOT ∧ ∀ i < ENTRIES,
    (Hw.isTable (ROOT - level) (s.load p i) = true →
      0 < level ∧ ∃ c, L c (level - 1) ∧ c < s.pages ∧
        (s.load p i &&& Hw.ADDR).toNat = s.poolIpa.toNat + c * 4096) ∧
    (Hw.isLeaf (ROOT - level) (s.load p i) = true →
      level = 0 ∧ Hw.global (s.load p i) = false ∧ s.load p i &&& Hw.CONTIGUOUS = 0 ∧
        (s.load p i &&& Hw.ADDR).setWidth 65 + 4096 ≤ len.setWidth 65)

/-- `Core` makes the pages' own levels safe to walk. -/
theorem Core.walkSafe {len : Word} {s : State} (hc : Core len s) : WalkSafe len s s.HasLevel := by
  intro p level hp
  obtain ⟨hpn, hl3, -⟩ := hc.lists.level_lt hp
  refine ⟨by have := hc.shape.nextLe; omega, hl3, fun i hi => ?_⟩
  obtain ⟨-, ht, hlf⟩ := core_hw_words hc hp hi
  refine ⟨fun h => ?_, hlf⟩
  obtain ⟨hk, c, hcl, -, hcp, hadd⟩ := ht h
  exact ⟨hk, c, hcl, hcp, hadd⟩

/-- The invariant makes the pages' own levels safe to walk. -/
theorem Inv.walkSafe {len : Word} {s : State} (hinv : Inv len s) : WalkSafe len s s.HasLevel :=
  hinv.core.walkSafe

/-- A walk from the address of a page with an `L` level stays on pool pages of the walk's `L`
level. -/
theorem walks_safe {len : Word} {s : State} {L : Nat → Nat → Prop} (hsh : s.Shape)
    (hs : WalkSafe len s L) {va : Word} {k : Nat} {t : Word} {k' : Nat} {t' : Word}
    (hw : Hw.Walks s.image va k t k' t') :
    ∀ p, L p (ROOT - k) → k ≤ ROOT → t.toNat = s.poolIpa.toNat + p * 4096 →
      ∃ p', L p' (ROOT - k') ∧ p' < s.pages ∧ k ≤ k' ∧ k' ≤ ROOT ∧
        t'.toNat = s.poolIpa.toNat + p' * 4096 := by
  induction hw with
  | here k t =>
    intro p hp hk ht
    exact ⟨p, hp, (hs p _ hp).1, Nat.le_refl _, hk, ht⟩
  | down k t td k' t' hr htab _ ih =>
    intro p hp hk ht
    obtain ⟨hpp, -, hwords⟩ := hs p _ hp
    rw [image_read hsh hpp ht] at hr
    obtain rfl := Option.some.inj hr
    have e : ROOT - (ROOT - k) = k := by omega
    obtain ⟨h0, c, hc, hcp, hadd⟩ :=
      (hwords _ (hw_index_lt va k)).1 (by rw [e]; exact htab)
    obtain ⟨p', hp', hpp', hk1, hk2, ht'⟩ :=
      ih c (by rw [show ROOT - (k + 1) = ROOT - k - 1 by omega]; exact hc) (by omega) hadd
    exact ⟨p', hp', hpp', by omega, hk2, ht'⟩

/-- The word a walk reads in a pool page with an `L` level is that page's word, and a leaf it ends
in is a non-global page descriptor at the last level, without the Contiguous bit, inside the
memory. -/
theorem walk_end_safe {len : Word} {s : State} {L : Nat → Nat → Prop} (hsh : s.Shape)
    (hs : WalkSafe len s L) {va : Word} {k : Nat} {t : Word} {p : Nat} (hp : L p (ROOT - k))
    (hk : k ≤ ROOT) (ht : t.toNat = s.poolIpa.toNat + p * 4096) :
    Hw.read s.image va k t = some (s.load p (Hw.index va k).toNat) ∧
    ∀ d, Hw.read s.image va k t = some d → Hw.isLeaf k d = true →
      k = 3 ∧ Hw.global d = false ∧ d &&& Hw.CONTIGUOUS = 0 ∧
        (d &&& Hw.ADDR).setWidth 65 + 4096 ≤ len.setWidth 65 := by
  obtain ⟨hpp, -, hwords⟩ := hs p _ hp
  refine ⟨image_read hsh hpp ht va k, fun d hr hl => ?_⟩
  rw [image_read hsh hpp ht] at hr
  obtain rfl := Option.some.inj hr
  have e : ROOT - (ROOT - k) = k := by omega
  obtain ⟨h0, hg, hct, hin⟩ := (hwords _ (hw_index_lt va k)).2 (by rw [e]; exact hl)
  refine ⟨?_, hg, hct, hin⟩
  have h3 : ROOT = 3 := rfl
  omega

end Wall.Shadow

namespace Wall

open Shadow

/-- A walk of the pool image from the address of a pool page with a level, at the Arm level that
matches it, reaches only pool pages whose level matches the walk's, reads their words, and ends in
no block, no Contiguous and no global leaf: a leaf it ends in is a page descriptor at level 3 with
nG set and its page inside the memory of `len` bytes.

Arm ARM (DDI 0487), "Translation table walks" and "Translation table descriptor formats", as
modelled by `Hw.Walks`, `Hw.read`, `Hw.isTable` and `Hw.isLeaf`. -/
theorem walks_in_pool {len : Word} {s : State} (hinv : Shadow.Inv len s) {va : Word} {k : Nat}
    {t : Word} {p : Nat} (hp : s.HasLevel p (ROOT - k)) (hk : k ≤ ROOT)
    (ht : t.toNat = s.poolIpa.toNat + p * 4096) {k' : Nat} {t' : Word}
    (hw : Hw.Walks s.image va k t k' t') :
    ∃ p', s.HasLevel p' (ROOT - k') ∧ p' < s.pages ∧ k ≤ k' ∧ k' ≤ ROOT ∧
      t'.toNat = s.poolIpa.toNat + p' * 4096 ∧
      Hw.read s.image va k' t' = some (s.load p' (Hw.index va k').toNat) ∧
      ∀ d, Hw.read s.image va k' t' = some d → Hw.isLeaf k' d = true →
        k' = 3 ∧ Hw.global d = false ∧ d &&& Hw.CONTIGUOUS = 0 ∧
          (d &&& Hw.ADDR).setWidth 65 + 4096 ≤ len.setWidth 65 := by
  have hsh := hinv.1.shape
  obtain ⟨p', hp', hpp', hkk, hk', ht'⟩ := walks_safe hsh hinv.walkSafe hw p hp hk ht
  exact ⟨p', hp', hpp', hkk, hk', ht', walk_end_safe hsh hinv.walkSafe hp' hk' ht'⟩

/-- The new four-page shadow: a walk that starts at page 0, which has level `ROOT`, reads for `va`
the word the shadow holds in a page with that level. -/
example : ∃ p', (Shadow.new 4 0x4000_0000).HasLevel p' (ROOT - 0) ∧ p' < 4 ∧
    Hw.read (Shadow.new 4 0x4000_0000).image 0x1000 0 0x4000_0000 =
      some ((Shadow.new 4 0x4000_0000).load p' (Hw.index 0x1000 0).toNat) := by
  obtain ⟨p', hp', hpp', -, -, -, hr, -⟩ := walks_in_pool inv_new_four (va := 0x1000) (k := 0)
    (p := 0) (t := 0x4000_0000) (Or.inl ⟨rfl, rfl⟩) (Nat.zero_le _) (by decide) (.here 0 _)
  exact ⟨p', hp', hpp', hr⟩

/-- A walk that starts at the root, the table at TTBR0's BADDR, which the lane sets to the pool's
page 0 (`Hw.Start.root`), stays in the pool as `walks_in_pool` says. -/
theorem walks_from_root {len : Word} {s : State} (hinv : Shadow.Inv len s) {root va : Word}
    (hroot : root &&& Hw.ADDR = s.poolIpa) {k' : Nat} {t' : Word}
    (hw : Hw.Walks s.image va 0 (root &&& Hw.ADDR) k' t') :
    ∃ p', s.HasLevel p' (ROOT - k') ∧ p' < s.pages ∧ k' ≤ ROOT ∧
      t'.toNat = s.poolIpa.toNat + p' * 4096 ∧
      Hw.read s.image va k' t' = some (s.load p' (Hw.index va k').toNat) ∧
      ∀ d, Hw.read s.image va k' t' = some d → Hw.isLeaf k' d = true →
        k' = 3 ∧ Hw.global d = false ∧ d &&& Hw.CONTIGUOUS = 0 ∧
          (d &&& Hw.ADDR).setWidth 65 + 4096 ≤ len.setWidth 65 := by
  obtain ⟨p', hp', hpp', -, rest⟩ := walks_in_pool hinv (k := 0) (p := 0)
    (Or.inl ⟨rfl, rfl⟩) (Nat.zero_le _) (by rw [hroot]; omega) hw
  exact ⟨p', hp', hpp', rest⟩

/-- The new four-page shadow: its root's walk is the root itself, page 0 at level `ROOT`. -/
example : ∃ p', (Shadow.new 4 0x4000_0000).HasLevel p' (ROOT - 0) ∧ p' < 4 := by
  obtain ⟨p', hp', hpp', -⟩ := walks_from_root inv_new_four (root := 0x4000_0000) (va := 0x1000)
    (by decide) (.here 0 _)
  exact ⟨p', hp', hpp'⟩

/-- After a fill, a re-levelling one too, the pages with a level before or after it are safe to
walk at that level: each page with a level before the fill keeps it, or lost it and lies at or
past the new `next`, where the fill writes nothing (`fill_old_levels`). -/
theorem fill_old_safe {len : Word} {s s' : State} {r : Fill} (mem : Word → Option Word)
    (pgd va : Word) (a : Access) (hinv : Shadow.Inv len s)
    (hf : Shadow.fill mem len pgd va a s = (s', r)) :
    WalkSafe len s' (fun p level => s'.HasLevel p level ∨ (s.HasLevel p level ∧ s'.next ≤ p)) := by
  obtain ⟨hinv', -⟩ := inv_fill mem pgd va a hinv hf
  obtain ⟨-, hpages, -⟩ := fill_frame mem pgd va a hinv hf
  have hold := (fill_old_levels mem pgd va a hinv hf).2
  intro q level hq
  have hlev : q < s'.pages ∧ level ≤ ROOT := by
    rcases hq with hq | ⟨hq, -⟩
    · obtain ⟨hqn, hl3, -⟩ := hinv'.core.lists.level_lt hq
      exact ⟨by have := hinv'.1.shape.nextLe; omega, hl3⟩
    · obtain ⟨hqn, hl3, -⟩ := hinv.core.lists.level_lt hq
      exact ⟨by have := hinv.1.shape.nextLe; rw [hpages]; omega, hl3⟩
  refine ⟨hlev.1, hlev.2, fun i hi => ?_⟩
  obtain ⟨ht, hlf⟩ := hold q level hq i hi
  refine ⟨fun h => ?_, hlf⟩
  obtain ⟨hk, c, hcl, -, hcp, hadd⟩ := ht h
  exact ⟨hk, c, hcl, hcp, hadd⟩

/-- Walks the CPU may make with walk entries cached before a fill, a re-levelling fill too, right
after that fill: from the address of a page with its level before the fill, which it keeps, or
lost and lies at or past the new `next` (`fill_old_levels`), a walk of the pool image after the
fill reaches only pool pages with a level before or after the fill that matches the walk's, and
ends in no block, no Contiguous and no global leaf. `clears_old_walks` carries this across the
clears after the fill; no second fill comes before the flush of the VM a re-level queues
(`RSys.Own.fill`). -/
theorem fill_old_walks {len : Word} {s s' : State} {r : Fill} (mem : Word → Option Word)
    (pgd va : Word) (a : Access) (hinv : Shadow.Inv len s)
    (hf : Shadow.fill mem len pgd va a s = (s', r)) {va' : Word} {k : Nat} {t : Word} {p : Nat}
    (hp : s'.HasLevel p (ROOT - k) ∨ (s.HasLevel p (ROOT - k) ∧ s'.next ≤ p))
    (hk : k ≤ ROOT)
    (ht : t.toNat = s'.poolIpa.toNat + p * 4096) {k' : Nat} {t' : Word}
    (hw : Hw.Walks s'.image va' k t k' t') :
    ∃ p', (s'.HasLevel p' (ROOT - k') ∨ (s.HasLevel p' (ROOT - k') ∧ s'.next ≤ p')) ∧
      p' < s'.pages ∧ k ≤ k' ∧ k' ≤ ROOT ∧ t'.toNat = s'.poolIpa.toNat + p' * 4096 ∧
      Hw.read s'.image va' k' t' = some (s'.load p' (Hw.index va' k').toNat) ∧
      ∀ d, Hw.read s'.image va' k' t' = some d → Hw.isLeaf k' d = true →
        k' = 3 ∧ Hw.global d = false ∧ d &&& Hw.CONTIGUOUS = 0 ∧
          (d &&& Hw.ADDR).setWidth 65 + 4096 ≤ len.setWidth 65 := by
  have hsh := (inv_fill mem pgd va a hinv hf).1.1.shape
  have hs := fill_old_safe mem pgd va a hinv hf
  obtain ⟨p', hp', hpp', hkk, hk', ht'⟩ := walks_safe hsh hs hw p hp hk ht
  exact ⟨p', hp', hpp', hkk, hk', ht', walk_end_safe hsh hs hp' hk' ht'⟩

/-- The shadows reached from `s` by range clears and clears of the whole tree. -/
inductive ClearsFrom (s : State) : State → Prop
  | refl : ClearsFrom s s
  | range {u u' : State} {op : TlbOp} (b e : Word) :
      ClearsFrom s u → Shadow.clearRange b e u = (u', op) → ClearsFrom s u'
  | all {u u' : State} {op : TlbOp} :
      ClearsFrom s u → Shadow.clearAll u = (u', op) → ClearsFrom s u'

/-- A clear that keeps every level and `next` and writes no page at or past `next` keeps the
pages with a level, or with an old level at or past `next`, safe to walk. -/
theorem walkSafe_clear {len : Word} {s u u' : State} (hu' : Shadow.Inv len u')
    (hlev : ∀ p level, u'.HasLevel p level ↔ u.HasLevel p level) (hnext : u'.next = u.next)
    (hfr : Shadow.Frame u u') (hipa : u'.poolIpa = u.poolIpa) (hpages : u'.pages = u.pages)
    (hs : WalkSafe len u (fun p level => u.HasLevel p level ∨ (s.HasLevel p level ∧ u.next ≤ p))) :
    WalkSafe len u'
      (fun p level => u'.HasLevel p level ∨ (s.HasLevel p level ∧ u'.next ≤ p)) := by
  intro p level hp
  rcases hp with hp | ⟨hp, hpn⟩
  · obtain ⟨hpp, hl, hw⟩ := hu'.walkSafe p level hp
    refine ⟨hpp, hl, fun i hi => ?_⟩
    obtain ⟨ht, hlf⟩ := hw i hi
    refine ⟨fun h => ?_, hlf⟩
    obtain ⟨hk, c, hc, hcp, hadd⟩ := ht h
    exact ⟨hk, c, Or.inl hc, hcp, hadd⟩
  · obtain ⟨hpp, hl, hw⟩ := hs p level (Or.inr ⟨hp, by rw [← hnext]; exact hpn⟩)
    refine ⟨by rw [hpages]; exact hpp, hl, fun i hi => ?_⟩
    obtain ⟨ht, hlf⟩ := hw i hi
    rw [hfr p hpn i]
    refine ⟨fun h => ?_, hlf⟩
    obtain ⟨hk, c, hc, hcp, hadd⟩ := ht h
    refine ⟨hk, c, ?_, by rw [hpages]; exact hcp, by rw [hipa]; exact hadd⟩
    rcases hc with hc | ⟨hc, hcn⟩
    · exact Or.inl ((hlev c _).mpr hc)
    · exact Or.inr ⟨hc, by rw [hnext]; exact hcn⟩

/-- After a fill and any clears after it, the invariant holds and the pages with a level, or with
a level before the fill at or past `next`, are safe to walk. -/
theorem clears_safe {len : Word} {s s' u : State} {r : Fill} (mem : Word → Option Word)
    (pgd va : Word) (a : Access) (hinv : Shadow.Inv len s)
    (hf : Shadow.fill mem len pgd va a s = (s', r)) (hcl : ClearsFrom s' u) :
    Shadow.Inv len u ∧
      WalkSafe len u (fun p level => u.HasLevel p level ∨ (s.HasLevel p level ∧ u.next ≤ p)) := by
  induction hcl with
  | refl => exact ⟨(inv_fill mem pgd va a hinv hf).1, fill_old_safe mem pgd va a hinv hf⟩
  | range b e _ hc ih =>
    obtain ⟨hinv', hlev, hnext, hfr⟩ := inv_clearRange b e ih.1 hc
    obtain ⟨-, hpo, -⟩ := Shadow.clearRange_spec b e ih.1 hc
    exact ⟨hinv', walkSafe_clear hinv' hlev hnext hfr hpo.1 hpo.2.1 ih.2⟩
  | all _ hc ih =>
    obtain ⟨hinv', hlev, hnext, hfr⟩ := inv_clearAll ih.1 hc
    obtain ⟨-, -, -, -, hipa, hpages, -⟩ := clearAll_spec ih.1.core
    rw [hc] at hipa hpages
    exact ⟨hinv', walkSafe_clear hinv' hlev hnext hfr hipa hpages ih.2⟩

/-- Walks the CPU may make with walk entries cached before a fill, a re-levelling fill too, across
that fill and any range clears and clears of the whole tree after it: each clear keeps every
level and `next` and writes no page at or past `next` (`inv_clearRange`, `inv_clearAll`), so a
walk from the address of a page with its level before the fill, kept or at or past `next`, still
reaches only pool pages with a level before or after that matches the walk's, and ends in no
block, no Contiguous and no global leaf. A second fill can write pages at or past `next`; that
case is outside this theorem. -/
theorem clears_old_walks {len : Word} {s s' u : State} {r : Fill} (mem : Word → Option Word)
    (pgd va : Word) (a : Access) (hinv : Shadow.Inv len s)
    (hf : Shadow.fill mem len pgd va a s = (s', r)) (hcl : ClearsFrom s' u)
    {va' : Word} {k : Nat} {t : Word} {p : Nat}
    (hp : u.HasLevel p (ROOT - k) ∨ (s.HasLevel p (ROOT - k) ∧ u.next ≤ p))
    (hk : k ≤ ROOT)
    (ht : t.toNat = u.poolIpa.toNat + p * 4096) {k' : Nat} {t' : Word}
    (hw : Hw.Walks u.image va' k t k' t') :
    ∃ p', (u.HasLevel p' (ROOT - k') ∨ (s.HasLevel p' (ROOT - k') ∧ u.next ≤ p')) ∧
      p' < u.pages ∧ k ≤ k' ∧ k' ≤ ROOT ∧ t'.toNat = u.poolIpa.toNat + p' * 4096 ∧
      Hw.read u.image va' k' t' = some (u.load p' (Hw.index va' k').toNat) ∧
      ∀ d, Hw.read u.image va' k' t' = some d → Hw.isLeaf k' d = true →
        k' = 3 ∧ Hw.global d = false ∧ d &&& Hw.CONTIGUOUS = 0 ∧
          (d &&& Hw.ADDR).setWidth 65 + 4096 ≤ len.setWidth 65 := by
  have hsafe := clears_safe mem pgd va a hinv hf hcl
  have hsh := hsafe.1.1.shape
  obtain ⟨p', hp', hpp', hkk, hk', ht'⟩ := walks_safe hsh hsafe.2 hw p hp hk ht
  exact ⟨p', hp', hpp', hkk, hk', ht', walk_end_safe hsh hsafe.2 hp' hk' ht'⟩

/-- After a fill and a clear of the whole tree on the new four-page shadow, a walk from the root,
which has its level throughout, is the root. -/
example : ∃ p', ((Shadow.clearAll (Shadow.fill (fun _ => none) 0x10000 0 0x1000 .read
      (Shadow.new 4 0x4000_0000)).1).1.HasLevel p' (ROOT - 0) ∨
      ((Shadow.new 4 0x4000_0000).HasLevel p' (ROOT - 0) ∧
        (Shadow.clearAll (Shadow.fill (fun _ => none) 0x10000 0 0x1000 .read
          (Shadow.new 4 0x4000_0000)).1).1.next ≤ p')) := by
  obtain ⟨p', hp', -⟩ := clears_old_walks (fun _ => none) 0 0x1000 .read inv_new_four
    (Prod.eta _).symm (.all .refl (Prod.eta _).symm) (va' := 0x1000) (k := 0) (p := 0)
    (t := (Shadow.clearAll (Shadow.fill (fun _ => none) 0x10000 0 0x1000 .read
      (Shadow.new 4 0x4000_0000)).1).1.poolIpa)
    (Or.inl (Or.inl ⟨rfl, rfl⟩)) (Nat.zero_le _) (by omega) (.here 0 _)
  exact ⟨p', hp'⟩

/-- After a fill on the new four-page shadow, a walk from the root, which has its level before and
after, is the root. -/
example : ∃ p', ((Shadow.fill (fun _ => none) 0x10000 0 0x1000 .read
      (Shadow.new 4 0x4000_0000)).1.HasLevel p' (ROOT - 0) ∨
      ((Shadow.new 4 0x4000_0000).HasLevel p' (ROOT - 0) ∧
        (Shadow.fill (fun _ => none) 0x10000 0 0x1000 .read
          (Shadow.new 4 0x4000_0000)).1.next ≤ p')) := by
  obtain ⟨p', hp', -⟩ := fill_old_walks (fun _ => none) 0 0x1000 .read inv_new_four
    (Prod.eta _).symm (va' := 0x1000) (k := 0) (p := 0)
    (t := (Shadow.fill (fun _ => none) 0x10000 0 0x1000 .read (Shadow.new 4 0x4000_0000)).1.poolIpa)
    (Or.inl (Or.inl ⟨rfl, rfl⟩)) (Nat.zero_le _) (by omega) (.here 0 _)
  exact ⟨p', hp'⟩

end Wall
