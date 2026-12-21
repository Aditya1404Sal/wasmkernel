-- SPDX-License-Identifier: MIT
-- Copyright (C) 2026 unkernel contributors

import Wall.Shadow
import Wall.Hw
import Wall.Layer1
import Std.Tactic.BVDecide

/-!
The shadow pool's invariant, `Shadow.Inv`, and the theorems that every operation of the exact model
in `Wall/Shadow.lean` keeps it.

The invariant has two parts:

- `TreeInv`, what the root reaches: every page has at most one level, kept until a re-level; a
  table descriptor at level `k` links a used page of level `k - 1` inside the pool, and no page is
  linked twice; every valid leaf is a `leaf_attr` leaf of some kernel PTE whose page lies inside
  `[0, len)`; the root is page 0 (the model's walks start there, as the TTBR0 the lane writes does);
  pages 1, 2 and 3 have levels 2, 1 and 0 whenever they have one (`FirstPath`).
- `PoolInv`, every page with a level: each word, read at the page's level, is 0, a table descriptor
  of a pool page of the next level, or (last level) a `leaf_attr` leaf. Pages without a level (at or
  past `next`) may hold anything: a new shadow over a pool a CPU reset left behind keeps old tables
  in them. A page loses its level only at a re-level, which queues a flush of the whole VM
  (`inv_fill`); the fill that re-levels makes pages 1 to 3 again, at the levels they had, and
  writes no page that lost its level (`fill_frame`), so walks cached before the re-level keep
  reading well-formed tables after that fill (`fill_old_levels`) and across the range clears and
  clears of the whole tree after it (`clears_old_walks`). A second fill before that flush runs can
  write those pages; nothing here covers it.

`Wall/Coverage.lean` builds on this: what each operation removes from the walks, and the TLB
operation it queues for that.

Levels are the shadow's: the root is `ROOT` (3) and leaf tables are 0; Arm's level is `ROOT - k`.
-/

namespace Wall.Shadow

namespace State

/-- The free list of `level`; empty for a level the pool does not have. -/
def fr (s : State) (level : Nat) : Array Nat := s.free[level]?.getD #[]

/-- The used list of `level`; empty for a level the pool does not have. -/
def us (s : State) (level : Nat) : Array Nat := s.used[level]?.getD #[]

/-- How many times page `p` is on the free and used lists of the `LEVELS` (3) levels below the
root. -/
def listed (s : State) (p : Nat) : Nat :=
  (s.fr 0).count p + (s.us 0).count p + (s.fr 1).count p + (s.us 1).count p +
    (s.fr 2).count p + (s.us 2).count p

/-- Page `p` is a table of `level`: the root (page 0) of `ROOT`, another page of the level whose
free or used list holds it. -/
def HasLevel (s : State) (p level : Nat) : Prop :=
  (p = 0 ∧ level = ROOT) ∨ p ∈ s.fr level ∨ p ∈ s.us level

/-- Page `p` is a table of `level` in the tree: the root, or a used page of that level. -/
def Live (s : State) (p level : Nat) : Prop :=
  (p = 0 ∧ level = ROOT) ∨ p ∈ s.us level

/-- The page the shadow's walk for `va` reaches after `n` steps from the root, if its tables are
there: the table of level `ROOT - n` on `va`'s path, which is Arm's level `n` (`slot_of`). -/
def tableAt (s : State) (va : Word) : Nat → Option Nat
  | 0 => some 0
  | n + 1 => (s.tableAt va n).bind fun p => s.child (s.load p (Lane.index va (ROOT - n)).toNat)

/-- The shadow's valid leaf for `va`, if any (`Shadow::leaf`). -/
def leafOf (s : State) (va : Word) : Option Word :=
  if va >>> VA_BITS ≠ 0 then none
  else (s.tableAt va ROOT).bind fun p =>
    if s.load p (Lane.index va 0).toNat &&& Lane.VALID ≠ 0 then
      some (s.load p (Lane.index va 0).toNat)
    else none

/-- The pool's shape, and what `Shadow::new` asserts: more pages than levels, a 4 KiB-aligned IPA
with the pool below 2^48. -/
structure Shape (s : State) : Prop where
  pages : ROOT < s.pages
  poolSize : s.pool.size = s.pages
  pageSize : ∀ p (h : p < s.pool.size), s.pool[p].size = ENTRIES
  ipaAligned : s.poolIpa &&& 0xfff = 0
  ipaEnd : s.poolIpa.toNat + s.pages * 4096 ≤ 2 ^ 48
  freeSize : s.free.size = LEVELS
  usedSize : s.used.size = LEVELS
  nextPos : 0 < s.next
  nextLe : s.next ≤ s.pages

/-- Pages 1, 2 and 3 have levels 2, 1 and 0 whenever they have one: every fill that starts from an
empty tree (after `new`, or a re-level) makes them, in that order, and no operation ends between
those three allocations. -/
def FirstPath (s : State) : Prop :=
  (s.next = 1 ∨ ROOT < s.next) ∧ ∀ p, 0 < p → p ≤ ROOT → p < s.next → s.HasLevel p (ROOT - p)

end State

/-- What the shadow writes into a table of `level`: 0; above the last level, the table descriptor
(`table_desc`) of a page of `level - 1`; at the last level, a leaf `leaf_attr` builds for some
kernel PTE whose page lies inside the memory of `len` bytes. -/
def WordOk (len : Word) (s : State) (level : Nat) (d : Word) : Prop :=
  d = 0 ∨ (0 < level ∧ ∃ c, s.HasLevel c (level - 1) ∧ d = Fence.poolTableDesc s.poolIpa c) ∨
    (level = 0 ∧ ∃ e, Lane.leafAttr (Lane.kernelLeaf len e) = some d)

/-- The part of the invariant about what the root reaches. -/
structure TreeInv (len : Word) (s : State) : Prop where
  shape : s.Shape
  /-- Every page has at most one level: pages 1 to `next - 1` are each on exactly one free or used
  list, once, and no other page is on any. A page keeps its level as it moves between its level's
  lists; only a re-level empties them. -/
  listed : ∀ p, s.listed p = if 0 < p ∧ p < s.next then 1 else 0
  firstPath : s.FirstPath
  /-- Each word of a table in the tree: 0; above the last level, the table descriptor of a used page
  of the level below, inside the pool; at the last level, a `leaf_attr` leaf of some kernel PTE. -/
  treeWords : ∀ p level, s.Live p level → ∀ i < ENTRIES,
    s.load p i = 0 ∨
    (0 < level ∧ ∃ c, c ∈ s.us (level - 1) ∧ 0 < c ∧ c < s.pages ∧
      s.load p i = Fence.poolTableDesc s.poolIpa c) ∨
    (level = 0 ∧ ∃ e, Lane.leafAttr (Lane.kernelLeaf len e) = some (s.load p i))
  /-- No page is linked twice from the tables of the tree. -/
  linkedOnce : ∀ p level p' level' i i' c, s.Live p level → 0 < level → s.Live p' level' →
    0 < level' → i < ENTRIES → i' < ENTRIES →
    s.load p i = Fence.poolTableDesc s.poolIpa c → s.load p' i' = Fence.poolTableDesc s.poolIpa c →
    p = p' ∧ i = i'

/-- The part of the invariant about every page with a level, reached from the root or not. -/
def PoolInv (len : Word) (s : State) : Prop :=
  ∀ p level, s.HasLevel p level → ∀ i < ENTRIES, WordOk len s level (s.load p i)

/-- The shadow pool's invariant, for a memory of `len` bytes. -/
def Inv (len : Word) (s : State) : Prop := TreeInv len s ∧ PoolInv len s

/-- Every page with a level in `s` keeps it in `s'`, or loses it with a flush of the VM pending,
lying at or past `s'.next` with its words unchanged. -/
def Kept (s s' : State) : Prop :=
  ∀ p level, s.HasLevel p level →
    s'.HasLevel p level ∨ (s'.relevelled = true ∧ s'.next ≤ p ∧ ∀ i, s'.load p i = s.load p i)

/-! Proof helpers: loads and stores, the pool's shape, table descriptors, indices. -/

namespace State

theorem load_store (s : State) {p i : Nat} (q j : Nat) (v : Word) (hp : p < s.pool.size)
    (hi : i < (s.pool[p]'hp).size) :
    (s.store p i v).load q j = if p = q ∧ i = j then v else s.load q j := by
  unfold load store
  simp only [Array.getElem?_modify]
  by_cases hpq : p = q
  · subst hpq
    rw [Array.getElem?_eq_getElem hp]
    by_cases hij : i = j
    · subst hij
      simp [hi]
    · simp [hij]
  · simp [hpq]

theorem load_zero (s : State) (p q j : Nat) :
    (s.zero p).load q j = if p = q then 0 else s.load q j := by
  unfold load zero
  simp only [Array.getElem?_setIfInBounds]
  by_cases hpq : p = q
  · subst hpq
    by_cases hp : p < s.pool.size
    · simp only [ite_true, hp, Option.bind_some, Array.getElem?_replicate]
      split <;> rfl
    · simp [hp]
  · simp [hpq]

theorem load_of_shape {s : State} (h : s.Shape) {p i : Nat} (hout : s.pages ≤ p ∨ ENTRIES ≤ i) :
    s.load p i = 0 := by
  unfold load
  rcases hout with hp | hi
  · rw [Array.getElem?_eq_none (by rw [h.poolSize]; exact hp)]
    rfl
  · by_cases hp : p < s.pool.size
    · rw [Array.getElem?_eq_getElem hp]
      simp only [Option.bind_some]
      rw [Array.getElem?_eq_none (by rw [h.pageSize p hp]; exact hi)]
      rfl
    · rw [Array.getElem?_eq_none (by omega)]
      rfl

/-- A store inside the pool changes that word only. -/
theorem load_store' {s : State} (h : s.Shape) {p i : Nat} (q j : Nat) (v : Word)
    (hp : p < s.pages) (hi : i < ENTRIES) :
    (s.store p i v).load q j = if p = q ∧ i = j then v else s.load q j :=
  load_store s q j v (by rw [h.poolSize]; exact hp) (by rw [h.pageSize]; exact hi)

theorem store_shape {s : State} (h : s.Shape) (p i : Nat) (v : Word) : (s.store p i v).Shape where
  pages := h.pages
  poolSize := by simp only [store, Array.size_modify]; exact h.poolSize
  pageSize := by
    intro q hq
    simp only [store, Array.getElem_modify]
    split
    · rw [Array.size_setIfInBounds]
      exact h.pageSize q (by simpa [store] using hq)
    · exact h.pageSize q (by simpa [store] using hq)
  ipaAligned := h.ipaAligned
  ipaEnd := h.ipaEnd
  freeSize := h.freeSize
  usedSize := h.usedSize
  nextPos := h.nextPos
  nextLe := h.nextLe

theorem zero_shape {s : State} (h : s.Shape) (p : Nat) : (s.zero p).Shape where
  pages := h.pages
  poolSize := by simp only [zero, Array.size_setIfInBounds]; exact h.poolSize
  pageSize := by
    intro q hq
    have hq' : q < s.pool.size := by simpa [zero] using hq
    simp only [zero]
    rw [Array.getElem_setIfInBounds hq']
    split
    · simp [ENTRIES]
    · exact h.pageSize q hq'
  ipaAligned := h.ipaAligned
  ipaEnd := h.ipaEnd
  freeSize := h.freeSize
  usedSize := h.usedSize
  nextPos := h.nextPos
  nextLe := h.nextLe

theorem child_zero (s : State) : s.child 0 = none := by
  simp [child, Lane.TYPE]

theorem child_lt {s : State} {d : Word} {c : Nat} (h : s.child d = some c) :
    0 < c ∧ c < s.pages := by
  unfold child at h
  split at h
  · cases h
  · split at h
    · cases h
    · simp only at h
      split at h
      · rename_i hc
        cases h
        simp only [bne_iff_ne, ne_eq, Bool.and_eq_true, decide_eq_true_eq] at hc
        exact ⟨Nat.pos_of_ne_zero hc.1, hc.2⟩
      · cases h

end State

/-- `Fence.poolTableDesc ipa c` is its page's address with the type bits; with the pool's IPA
aligned and the pool below 2^48, that address is `ipa + c * 4096` exactly. -/
theorem desc_bits {s : State} (h : s.Shape) {c : Nat} (hc : c < s.pages) :
    (s.poolIpa + BitVec.ofNat 64 c * 4096).toNat = s.poolIpa.toNat + c * 4096 ∧
    Fence.poolTableDesc s.poolIpa c &&& Lane.TYPE = Lane.TYPE ∧
    Fence.poolTableDesc s.poolIpa c &&& Lane.OA = s.poolIpa + BitVec.ofNat 64 c * 4096 ∧
    Fence.poolTableDesc s.poolIpa c &&& 1 = 1 := by
  have hend := h.ipaEnd
  have hipa := h.ipaAligned
  have hx : (s.poolIpa + BitVec.ofNat 64 c * 4096).toNat = s.poolIpa.toNat + c * 4096 := by
    rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    have h4096 : (4096 : Word).toNat = 4096 := rfl
    rw [h4096]
    have : c * 4096 < 2 ^ 48 := by omega
    rw [Nat.mod_eq_of_lt (a := c) (by omega), Nat.mod_eq_of_lt (a := c * 4096) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  generalize hX : s.poolIpa + BitVec.ofNat 64 c * 4096 = X at hx
  have hlow : X &&& 0xfff = 0 := by
    have hn : (s.poolIpa &&& 0xfff).toNat = 0 := by rw [hipa]; rfl
    have h4095 : (0xfff : Word).toNat = 2 ^ 12 - 1 := rfl
    rw [BitVec.toNat_and, h4095, Nat.and_two_pow_sub_one_eq_mod] at hn
    have hn' : s.poolIpa.toNat % 4096 = 0 := hn
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, h4095, Nat.and_two_pow_sub_one_eq_mod, hx]
    show (s.poolIpa.toNat + c * 4096) % 4096 = 0
    omega
  have hhigh : X < 0x1_0000_0000_0000 := by
    rw [BitVec.lt_def, hx]
    have : (0x1_0000_0000_0000 : Word).toNat = 2 ^ 48 := rfl
    rw [this]
    omega
  refine ⟨hx, ?_, ?_, ?_⟩ <;> simp only [Fence.poolTableDesc, Lane.TYPE, Lane.OA, hX]
  · bv_decide
  · revert hlow hhigh
    bv_decide
  · bv_decide

namespace State

theorem child_desc {s : State} (h : s.Shape) {c : Nat} (hc0 : 0 < c) (hc : c < s.pages) :
    s.child (Fence.poolTableDesc s.poolIpa c) = some c := by
  obtain ⟨hx, hty, hoa, -⟩ := desc_bits h hc
  unfold child
  rw [hty, hoa]
  have hge : ¬ (s.poolIpa + BitVec.ofNat 64 c * 4096 < s.poolIpa) := by
    rw [BitVec.lt_def, hx]
    omega
  have hsub : ((s.poolIpa + BitVec.ofNat 64 c * 4096) - s.poolIpa).toNat / 4096 = c := by
    rw [BitVec.toNat_sub, hx]
    have := s.poolIpa.isLt
    have hend := h.ipaEnd
    omega
  simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, hge, hsub]
  simp [Nat.pos_iff_ne_zero.mp hc0, hc]

theorem desc_ne_zero {s : State} (h : s.Shape) {c : Nat} (hc : c < s.pages) :
    Fence.poolTableDesc s.poolIpa c ≠ 0 := by
  intro h0
  have := (desc_bits h hc).2.2.2
  rw [h0] at this
  exact absurd this (by decide)

theorem desc_inj {s : State} (h : s.Shape) {c c' : Nat} (hc0 : 0 < c) (hc : c < s.pages)
    (hc0' : 0 < c') (hc' : c' < s.pages)
    (heq : Fence.poolTableDesc s.poolIpa c = Fence.poolTableDesc s.poolIpa c') : c = c' := by
  have h1 := child_desc h hc0 hc
  rw [heq, child_desc h hc0' hc'] at h1
  exact (Option.some.inj h1).symm

end State

theorem index_toNat (va : Word) (l : Nat) :
    (Lane.index va l).toNat = va.toNat / 2 ^ (12 + 9 * l) % 512 := by
  unfold Lane.index
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight]
  have h511 : (511 : Word).toNat = 2 ^ 9 - 1 := rfl
  rw [h511, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]

theorem index_lt (va : Word) (l : Nat) : (Lane.index va l).toNat < ENTRIES := by
  rw [index_toNat]
  exact Nat.mod_lt _ (by decide)

/-! Proof helpers: the free and used lists, and levels. -/

theorem bind_some_iff {α β : Type} {o : Option α} {f : α → Option β} {b : β} :
    o.bind f = some b ↔ ∃ a, o = some a ∧ f a = some b := by
  cases o <;> simp

namespace State

theorem fr_of_size {s : State} (h : s.free.size = LEVELS) {k : Nat} (hk : LEVELS ≤ k) :
    s.fr k = #[] := by
  unfold fr
  rw [Array.getElem?_eq_none (by omega)]
  rfl

theorem us_of_size {s : State} (h : s.used.size = LEVELS) {k : Nat} (hk : LEVELS ≤ k) :
    s.us k = #[] := by
  unfold us
  rw [Array.getElem?_eq_none (by omega)]
  rfl

theorem levels_cases {k : Nat} (hk : k < LEVELS) : k = 0 ∨ k = 1 ∨ k = 2 := by
  simp only [LEVELS] at hk
  omega

theorem listed_ge {s : State} {k : Nat} (hk : k < LEVELS) (p : Nat) :
    (s.fr k).count p + (s.us k).count p ≤ s.listed p := by
  unfold listed
  rcases levels_cases hk with rfl | rfl | rfl <;> omega

theorem listed_ge₂ {s : State} {k k' : Nat} (hk : k < LEVELS) (hk' : k' < LEVELS) (hne : k ≠ k')
    (p : Nat) :
    (s.fr k).count p + (s.us k).count p + ((s.fr k').count p + (s.us k').count p) ≤
      s.listed p := by
  unfold listed
  rcases levels_cases hk with rfl | rfl | rfl <;> rcases levels_cases hk' with rfl | rfl | rfl <;>
    first | omega | exact absurd rfl hne

/-- What the invariant says about the lists. -/
structure Lists (s : State) : Prop where
  shape : s.Shape
  listed : ∀ p, s.listed p = if 0 < p ∧ p < s.next then 1 else 0

theorem Lists.le_one {s : State} (h : s.Lists) (p : Nat) : s.listed p ≤ 1 := by
  rw [h.listed p]
  split <;> omega

theorem Lists.mem {s : State} (h : s.Lists) {p k : Nat} (hm : p ∈ s.fr k ∨ p ∈ s.us k) :
    0 < p ∧ p < s.next ∧ k < LEVELS := by
  by_cases hk : k < LEVELS
  · have h1 := listed_ge (s := s) hk p
    have h2 : 0 < (s.fr k).count p + (s.us k).count p := by
      rcases hm with hm | hm
      · have := Array.count_pos_iff.mpr hm
        omega
      · have := Array.count_pos_iff.mpr hm
        omega
    have h3 := h.listed p
    split at h3
    · rename_i hc
      exact ⟨hc.1, hc.2, hk⟩
    · omega
  · rw [fr_of_size h.shape.freeSize (by omega), us_of_size h.shape.usedSize (by omega)] at hm
    simp at hm

theorem Lists.unique {s : State} (h : s.Lists) {p k k' : Nat} (h1 : s.HasLevel p k)
    (h2 : s.HasLevel p k') : k = k' := by
  rcases h1 with ⟨rfl, rfl⟩ | h1
  · rcases h2 with ⟨-, rfl⟩ | h2
    · rfl
    · exact absurd (h.mem h2).1 (Nat.lt_irrefl 0)
  · rcases h2 with ⟨rfl, rfl⟩ | h2
    · exact absurd (h.mem h1).1 (Nat.lt_irrefl 0)
    · obtain ⟨-, -, hk⟩ := h.mem h1
      obtain ⟨-, -, hk'⟩ := h.mem h2
      refine Decidable.byContradiction fun hne => ?_
      have h3 := listed_ge₂ (s := s) hk hk' hne p
      have h4 : 0 < (s.fr k).count p + (s.us k).count p := by
        rcases h1 with hm | hm <;> have := Array.count_pos_iff.mpr hm <;> omega
      have h5 : 0 < (s.fr k').count p + (s.us k').count p := by
        rcases h2 with hm | hm <;> have := Array.count_pos_iff.mpr hm <;> omega
      have := h.le_one p
      omega

/-- A free page is used at no level, and on its free list once. -/
theorem Lists.free_not_used {s : State} (h : s.Lists) {p k k' : Nat} (hf : p ∈ s.fr k) :
    p ∉ s.us k' ∧ (s.fr k).count p = 1 := by
  obtain ⟨-, -, hk⟩ := h.mem (Or.inl hf)
  have hc := Array.count_pos_iff.mpr hf
  have hle := h.le_one p
  have h1 := listed_ge (s := s) hk p
  refine ⟨fun hu => ?_, by omega⟩
  obtain ⟨-, -, hk'⟩ := h.mem (Or.inr hu)
  have hc' := Array.count_pos_iff.mpr hu
  by_cases hkk : k = k'
  · subst hkk
    omega
  · have := listed_ge₂ (s := s) hk hk' hkk p
    omega

/-- A page past `next` is on no list. -/
theorem Lists.not_mem_of_ge {s : State} (h : s.Lists) {p k : Nat} (hp : s.next ≤ p) :
    p ∉ s.fr k ∧ p ∉ s.us k :=
  ⟨fun hm => absurd (h.mem (Or.inl hm)).2.1 (by omega),
    fun hm => absurd (h.mem (Or.inr hm)).2.1 (by omega)⟩

theorem Lists.live_lt {s : State} (h : s.Lists) {p k : Nat} (hl : s.Live p k) : p < s.next := by
  rcases hl with ⟨rfl, -⟩ | hl
  · exact h.shape.nextPos
  · exact (h.mem (Or.inr hl)).2.1

theorem Lists.level_lt {s : State} (h : s.Lists) {p k : Nat} (hl : s.HasLevel p k) :
    p < s.next ∧ k ≤ ROOT ∧ (p = 0 ↔ k = ROOT) := by
  rcases hl with ⟨rfl, rfl⟩ | hl
  · exact ⟨h.shape.nextPos, Nat.le_refl _, ⟨fun _ => rfl, fun _ => rfl⟩⟩
  · obtain ⟨h0, h1, h2⟩ := h.mem hl
    simp only [LEVELS, ROOT] at h2 ⊢
    exact ⟨h1, by omega, ⟨fun h => by omega, fun h => by omega⟩⟩

theorem Live.hasLevel {s : State} {p k : Nat} (h : s.Live p k) : s.HasLevel p k := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr h)

theorem child_congr {s s' : State} (hipa : s'.poolIpa = s.poolIpa) (hpages : s'.pages = s.pages)
    (d : Word) : s'.child d = s.child d := by
  unfold child
  rw [hipa, hpages]

end State

/-! The invariant without its first-path part, which also holds between the steps of one fill. -/

/-- `Inv` without `FirstPath`, with the tree's links stated through `child`. -/
structure Core (len : Word) (s : State) : Prop where
  lists : s.Lists
  linksUsed : ∀ p level i c, s.Live p level → 0 < level → i < ENTRIES →
    s.child (s.load p i) = some c → c ∈ s.us (level - 1)
  linkedOnce : ∀ p level p' level' i i' c, s.Live p level → 0 < level → s.Live p' level' →
    0 < level' → i < ENTRIES → i' < ENTRIES → s.child (s.load p i) = some c →
    s.child (s.load p' i') = some c → p = p' ∧ i = i'
  pool : PoolInv len s

/-- A shadow leaf is a valid page descriptor (bits 1:0 = 0b11) with nG set and no Contiguous
bit. -/
theorem leaf_shape {len e d : Word} (h : Lane.leafAttr (Lane.kernelLeaf len e) = some d) :
    d &&& 0b11 = 0b11 ∧ d &&& Hw.NG = Hw.NG ∧ d &&& Hw.CONTIGUOUS = 0 ∧ d &&& Lane.VALID = 1 := by
  have h1 := l1_shape len e d h
  simp only [Lane.OA, Lane.AP, Lane.UXN, Lane.LEAF, Lane.TYPE, Lane.ATTR_NORMAL, Lane.SH_INNER,
    Lane.AF, Lane.NG, Lane.PXN, Hw.NG, Hw.CONTIGUOUS, Lane.VALID] at h1 ⊢
  revert h1
  bv_decide

theorem desc_low (ipa : Word) (c : Nat) : Fence.poolTableDesc ipa c &&& 0b11 = 0b11 := by
  simp only [Fence.poolTableDesc, Lane.TYPE]
  bv_decide

theorem desc_ne_zero' (ipa : Word) (c : Nat) : Fence.poolTableDesc ipa c ≠ 0 := by
  intro h
  have := desc_low ipa c
  rw [h] at this
  exact absurd this (by decide)

theorem WordOk.mono {len : Word} {s s' : State} {k : Nat} {d : Word} (h : WordOk len s k d)
    (hl : ∀ c k, s.HasLevel c k → s'.HasLevel c k) (hipa : s'.poolIpa = s.poolIpa) :
    WordOk len s' k d := by
  rcases h with h | ⟨hk, c, hc, hd⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨hk, c, hl c _ hc, by rw [hipa]; exact hd⟩)
  · exact Or.inr (Or.inr h)

theorem WordOk.child {len : Word} {s : State} (hl : s.Lists) {k : Nat} {d : Word}
    (h : WordOk len s k d) (hk : 0 < k) (hk3 : k ≤ ROOT) {c : Nat} (hc : s.child d = some c) :
    d = Fence.poolTableDesc s.poolIpa c ∧ s.HasLevel c (k - 1) := by
  rcases h with rfl | ⟨-, c', hc', rfl⟩ | ⟨rfl, -⟩
  · rw [State.child_zero] at hc
    cases hc
  · obtain ⟨hlt, -, h0⟩ := hl.level_lt hc'
    have hc0 : 0 < c' := by
      rcases Nat.eq_zero_or_pos c' with h | h
      · have := h0.mp h
        simp only [ROOT] at this hk3
        omega
      · exact h
    rw [State.child_desc hl.shape hc0 (by have := hl.shape.nextLe; omega)] at hc
    cases hc
    exact ⟨rfl, hc'⟩
  · exact absurd hk (Nat.lt_irrefl 0)

theorem WordOk.eq_zero_of_child {len : Word} {s : State} (hl : s.Lists) {k : Nat} {d : Word}
    (h : WordOk len s k d) (hk : 0 < k) (hk3 : k ≤ ROOT) (hc : s.child d = none) : d = 0 := by
  rcases h with h | ⟨-, c', hc', rfl⟩ | ⟨rfl, -⟩
  · exact h
  · obtain ⟨hlt, -, h0⟩ := hl.level_lt hc'
    have hc0 : 0 < c' := by
      rcases Nat.eq_zero_or_pos c' with h | h
      · have := h0.mp h
        simp only [ROOT] at this hk3
        omega
      · exact h
    rw [State.child_desc hl.shape hc0 (by have := hl.shape.nextLe; omega)] at hc
    cases hc
  · exact absurd hk (Nat.lt_irrefl 0)

theorem WordOk.eq_zero_of_invalid {len : Word} {s : State} {d : Word} (h : WordOk len s 0 d)
    (hv : d &&& Lane.VALID = 0) : d = 0 := by
  rcases h with h | ⟨hk, -⟩ | ⟨-, e, he⟩
  · exact h
  · exact absurd hk (Nat.lt_irrefl 0)
  · rw [(leaf_shape he).2.2.2] at hv
    exact absurd hv (by decide)

namespace Core

theorem shape {len : Word} {s : State} (h : Core len s) : s.Shape := h.lists.shape

theorem word {len : Word} {s : State} (h : Core len s) {p k i : Nat} (hp : s.HasLevel p k)
    (hi : i < ENTRIES) : WordOk len s k (s.load p i) :=
  h.pool p k hp i hi

/-- A word of a table of the tree that links a page: its table descriptor, of a used page. -/
theorem link {len : Word} {s : State} (h : Core len s) {p k i c : Nat} (hp : s.Live p k)
    (hk : 0 < k) (hi : i < ENTRIES) (hc : s.child (s.load p i) = some c) :
    s.load p i = Fence.poolTableDesc s.poolIpa c ∧ c ∈ s.us (k - 1) ∧ 0 < c ∧ c < s.next := by
  have hk3 := (h.lists.level_lt hp.hasLevel).2.1
  have hw := (h.word hp.hasLevel hi).child h.lists hk hk3 hc
  have hu := h.linksUsed p k i c hp hk hi hc
  obtain ⟨h0, h1, -⟩ := h.lists.mem (Or.inr hu)
  exact ⟨hw.1, hu, h0, h1⟩

/-- A word of a table of the tree that links nothing is 0. -/
theorem zero_of_child {len : Word} {s : State} (h : Core len s) {p k i : Nat} (hp : s.HasLevel p k)
    (hk : 0 < k) (hi : i < ENTRIES) (hc : s.child (s.load p i) = none) : s.load p i = 0 :=
  (h.word hp hi).eq_zero_of_child h.lists hk (h.lists.level_lt hp).2.1 hc

end Core

theorem Inv.core {len : Word} {s : State} (h : Inv len s) : Core len s := by
  obtain ⟨ht, hp⟩ := h
  have hl : s.Lists := ⟨ht.shape, ht.listed⟩
  have hlink : ∀ p k i c, s.Live p k → 0 < k → i < ENTRIES → s.child (s.load p i) = some c →
      s.load p i = Fence.poolTableDesc s.poolIpa c ∧ c ∈ s.us (k - 1) := by
    intro p k i c hlv hk hi hc
    rcases ht.treeWords p k hlv i hi with h0 | ⟨-, c', hu, h0', hlt, hd⟩ | ⟨rfl, -⟩
    · rw [h0, State.child_zero] at hc
      cases hc
    · rw [hd, State.child_desc ht.shape h0' hlt] at hc
      cases hc
      exact ⟨hd, hu⟩
    · exact absurd hk (Nat.lt_irrefl 0)
  refine ⟨hl, fun p k i c hlv hk hi hc => (hlink p k i c hlv hk hi hc).2, ?_, hp⟩
  intro p k p' k' i i' c hlv hk hlv' hk' hi hi' hc hc'
  exact ht.linkedOnce p k p' k' i i' c hlv hk hlv' hk' hi hi'
    (hlink p k i c hlv hk hi hc).1 (hlink p' k' i' c hlv' hk' hi' hc').1

theorem Core.inv {len : Word} {s : State} (h : Core len s) (hf : s.FirstPath) : Inv len s := by
  refine ⟨⟨h.shape, h.lists.listed, hf, ?_, ?_⟩, h.pool⟩
  · intro p k hlv i hi
    rcases h.word hlv.hasLevel hi with h0 | ⟨hk, c, hc, hd⟩ | hleaf
    · exact Or.inl h0
    · have hk3 := (h.lists.level_lt hlv.hasLevel).2.1
      have hch : s.child (s.load p i) = some c := by
        have := (show WordOk len s k (s.load p i) from Or.inr (Or.inl ⟨hk, c, hc, hd⟩))
        obtain ⟨hlt, -, h0⟩ := h.lists.level_lt hc
        have hc0 : 0 < c := by
          rcases Nat.eq_zero_or_pos c with hz | hz
          · have := h0.mp hz
            simp only [ROOT] at this hk3
            omega
          · exact hz
        rw [hd]
        exact State.child_desc h.shape hc0 (by have := h.shape.nextLe; omega)
      obtain ⟨-, hu, h0, hlt⟩ := h.link hlv hk hi hch
      exact Or.inr (Or.inl ⟨hk, c, hu, h0, by have := h.shape.nextLe; omega, hd⟩)
    · exact Or.inr (Or.inr hleaf)
  · intro p k p' k' i i' c hlv hk hlv' hk' hi hi' hd hd'
    rcases h.word hlv.hasLevel hi with h0 | ⟨-, c₀, hc₀, hd₀⟩ | ⟨rfl, -⟩
    · exact absurd (h0 ▸ hd).symm (desc_ne_zero' _ _)
    · have hk3 := (h.lists.level_lt hlv.hasLevel).2.1
      obtain ⟨hlt, -, h0⟩ := h.lists.level_lt hc₀
      have hc0 : 0 < c₀ := by
        rcases Nat.eq_zero_or_pos c₀ with hz | hz
        · have := h0.mp hz
          simp only [ROOT] at this hk3
          omega
        · exact hz
      have hch : s.child (s.load p i) = some c₀ := by
        rw [hd₀]
        exact State.child_desc h.shape hc0 (by have := h.shape.nextLe; omega)
      have hch' : s.child (s.load p' i') = some c₀ := by rw [hd', ← hd]; exact hch
      exact h.linkedOnce p k p' k' i i' c₀ hlv hk hlv' hk' hi hi' hch hch'
    · exact absurd hk (Nat.lt_irrefl 0)

/-! Walks of the shadow from its root. -/

/-- `s'` keeps every table and leaf the walks of `s` reach. -/
def Keeps (s s' : State) : Prop :=
  (∀ va n p, n ≤ ROOT → s.tableAt va n = some p → s'.tableAt va n = some p) ∧
  ∀ va d, s.leafOf va = some d → s'.leafOf va = some d

theorem Keeps.refl (s : State) : Keeps s s := ⟨fun _ _ _ _ h => h, fun _ _ h => h⟩

theorem Keeps.trans {a b c : State} (h₁ : Keeps a b) (h₂ : Keeps b c) : Keeps a c :=
  ⟨fun va n p hn h => h₂.1 va n p hn (h₁.1 va n p hn h), fun va d h => h₂.2 va d (h₁.2 va d h)⟩

namespace State

theorem tableAt_succ (s : State) (va : Word) (n : Nat) :
    s.tableAt va (n + 1) =
      (s.tableAt va n).bind fun p => s.child (s.load p (Lane.index va (ROOT - n)).toNat) := rfl

theorem tableAt_live {len : Word} {s : State} (hc : Core len s) (va : Word) :
    ∀ n p, n ≤ ROOT → s.tableAt va n = some p → s.Live p (ROOT - n)
  | 0, p, _, h => by
    simp only [tableAt, Option.some.injEq] at h
    subst h
    exact Or.inl ⟨rfl, rfl⟩
  | n + 1, p, hn, h => by
    rw [tableAt_succ] at h
    obtain ⟨q, hq, hch⟩ := bind_some_iff.mp h
    have hlq := tableAt_live hc va n q (by omega) hq
    have hu := hc.linksUsed q (ROOT - n) _ p hlq (by simp only [ROOT] at hn ⊢; omega)
      (index_lt va _) hch
    have e : ROOT - n - 1 = ROOT - (n + 1) := by omega
    rw [e] at hu
    exact Or.inr hu

/-- The tables a walk reaches above the leaf table are tables of the tree above the last level. -/
theorem tableAt_live' {len : Word} {s : State} (hc : Core len s) (va : Word) {n p : Nat}
    (hn : n < ROOT) (h : s.tableAt va n = some p) : s.Live p (ROOT - n) ∧ 0 < ROOT - n :=
  ⟨tableAt_live hc va n p (Nat.le_of_lt hn) h, by omega⟩

theorem leafOf_eq_some {s : State} {va d : Word} (h : s.leafOf va = some d) :
    va >>> VA_BITS = 0 ∧ ∃ p, s.tableAt va ROOT = some p ∧
      s.load p (Lane.index va 0).toNat = d ∧ d &&& Lane.VALID ≠ 0 := by
  unfold leafOf at h
  split at h
  · cases h
  · rename_i hva
    refine ⟨by simpa using hva, ?_⟩
    obtain ⟨p, hp, hd⟩ := bind_some_iff.mp h
    refine ⟨p, hp, ?_⟩
    split at hd
    · cases hd
      exact ⟨rfl, by assumption⟩
    · cases hd

theorem leafOf_of {s : State} {va : Word} {p : Nat} (hva : va >>> VA_BITS = 0)
    (hp : s.tableAt va ROOT = some p) (hv : s.load p (Lane.index va 0).toNat &&& Lane.VALID ≠ 0) :
    s.leafOf va = some (s.load p (Lane.index va 0).toNat) := by
  unfold leafOf
  rw [ite_eq_right (fun h => h hva), hp]
  exact ite_eq_left hv

theorem leafOf_none {s : State} {va : Word} {p : Nat} (hp : s.tableAt va ROOT = some p)
    (hv : s.load p (Lane.index va 0).toNat &&& Lane.VALID = 0) : s.leafOf va = none := by
  unfold leafOf
  simp [hp, hv]

end State

/-- A change that keeps every nonzero word of the tree's tables keeps every walk. -/
theorem keeps_of_live {len : Word} {s s' : State} (hc : Core len s)
    (hipa : s'.poolIpa = s.poolIpa) (hpages : s'.pages = s.pages)
    (hl : ∀ p k j, s.Live p k → s.load p j ≠ 0 → s'.load p j = s.load p j) : Keeps s s' := by
  have ht : ∀ va n p, n ≤ ROOT → s.tableAt va n = some p → s'.tableAt va n = some p := by
    intro va n
    induction n with
    | zero => intro p _ h; exact h
    | succ n ih =>
      intro p hn h
      rw [State.tableAt_succ] at h ⊢
      obtain ⟨q, hq, hch⟩ := bind_some_iff.mp h
      have hlq := State.tableAt_live hc va n q (by omega) hq
      have hne : s.load q (Lane.index va (ROOT - n)).toNat ≠ 0 := by
        intro h0
        rw [h0, State.child_zero] at hch
        cases hch
      rw [ih q (by omega) hq, Option.bind_some, hl q _ _ hlq hne, State.child_congr hipa hpages]
      exact hch
  refine ⟨ht, fun va d h => ?_⟩
  obtain ⟨hva, p, hp, hd, hv⟩ := State.leafOf_eq_some h
  have hlp := State.tableAt_live hc va ROOT p (Nat.le_refl _) hp
  have hne : s.load p (Lane.index va 0).toNat ≠ 0 := by
    intro h0
    rw [hd] at h0
    rw [h0] at hv
    exact hv rfl
  have h1 := State.leafOf_of hva (ht va ROOT p (Nat.le_refl _) hp)
    (by rw [hl p _ _ hlp hne, hd]; exact hv)
  rw [h1, hl p _ _ hlp hne, hd]

/-- A change that keeps every word of the tree's tables above the last level keeps every walk to
a leaf table, both ways. -/
theorem tableAt_eq_of_tables {len : Word} {s s' : State} (hc : Core len s)
    (hipa : s'.poolIpa = s.poolIpa) (hpages : s'.pages = s.pages)
    (ht : ∀ p k j, s.Live p k → 0 < k → s'.load p j = s.load p j) (va : Word) :
    ∀ n, n ≤ ROOT → s'.tableAt va n = s.tableAt va n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    rw [State.tableAt_succ, State.tableAt_succ, ih (by omega)]
    cases hq : s.tableAt va n with
    | none => rfl
    | some q =>
      have hlq := State.tableAt_live' hc va (by omega) hq
      simp only [Option.bind_some]
      rw [ht q _ _ hlq.1 hlq.2, State.child_congr hipa hpages]

/-- Two walks that reach the same table agree on the indices above it: no table is linked
twice. -/
theorem tableAt_inj {len : Word} {s : State} (hc : Core len s) (va va' : Word) :
    ∀ n p, n ≤ ROOT → s.tableAt va n = some p → s.tableAt va' n = some p →
      ∀ t, t < n → Lane.index va (ROOT - t) = Lane.index va' (ROOT - t) := by
  intro n
  induction n with
  | zero => intro _ _ _ _ t ht; exact absurd ht (Nat.not_lt_zero t)
  | succ n ih =>
    intro p hn h h' t ht
    rw [State.tableAt_succ] at h h'
    obtain ⟨q, hq, hch⟩ := bind_some_iff.mp h
    obtain ⟨q', hq', hch'⟩ := bind_some_iff.mp h'
    have hl := State.tableAt_live' hc va (by omega) hq
    have hl' := State.tableAt_live' hc va' (by omega) hq'
    obtain ⟨rfl, hi⟩ := hc.linkedOnce q _ q' _ _ _ p hl.1 hl.2 hl'.1 hl'.2 (index_lt _ _)
      (index_lt _ _) hch hch'
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
    · exact ih q (by omega) hq hq' t ht
    · exact BitVec.eq_of_toNat_eq hi

/-- Two user addresses whose indices agree at all four levels lie in the same page. -/
theorem page_eq_of_index {va va' : Word} (hva : va >>> VA_BITS = 0) (hva' : va' >>> VA_BITS = 0)
    (h3 : Lane.index va 3 = Lane.index va' 3) (h2 : Lane.index va 2 = Lane.index va' 2)
    (h1 : Lane.index va 1 = Lane.index va' 1) (h0 : Lane.index va 0 = Lane.index va' 0) :
    va &&& ~~~(Lane.PAGE - 1) = va' &&& ~~~(Lane.PAGE - 1) := by
  simp only [Lane.index, Lane.PAGE, VA_BITS] at *
  revert hva hva' h3 h2 h1 h0
  bv_decide

/-! The steps every operation is made of keep `Core`. -/

/-- `s'` writes no page at or past its own `next`. -/
def Frame (s s' : State) : Prop := ∀ p, s'.next ≤ p → ∀ i, s'.load p i = s.load p i

theorem Frame.refl (s : State) : Frame s s := fun _ _ _ => rfl

theorem Frame.trans {a b c : State} (h₁ : Frame a b) (h₂ : Frame b c) (hn : b.next ≤ c.next) :
    Frame a c := fun p hp i => by rw [h₂ p hp i, h₁ p (by omega) i]

/-- No table of the tree above the last level links `c`. -/
def NotLinked (s : State) (c : Nat) : Prop :=
  ∀ q k j, s.Live q k → 0 < k → j < ENTRIES → s.child (s.load q j) ≠ some c

namespace State

theorem Lists.store {s : State} (h : s.Lists) (p i : Nat) (v : Word) : (s.store p i v).Lists :=
  ⟨store_shape h.shape p i v, h.listed⟩

theorem Lists.zero {s : State} (h : s.Lists) (p : Nat) : (s.zero p).Lists :=
  ⟨zero_shape h.shape p, h.listed⟩

end State

/-- A store of a word `WordOk` allows into a leaf table keeps `Core`. -/
theorem core_store_leaf {len : Word} {s : State} (hc : Core len s) {p i : Nat} {v : Word}
    (hp : s.HasLevel p 0) (hi : i < ENTRIES) (hv : WordOk len s 0 v) :
    Core len (s.store p i v) := by
  have hpp : p < s.pages := by
    have := (hc.lists.level_lt hp).1
    have := hc.shape.nextLe
    omega
  have hld := fun q j => State.load_store' hc.shape q j v hpp hi
  have hne : ∀ q k, s.HasLevel q k → 0 < k → q ≠ p := by
    intro q k hq hk hqp
    subst hqp
    have := hc.lists.unique hq hp
    omega
  refine ⟨hc.lists.store p i v, ?_, ?_, ?_⟩
  · intro q k j c hq hk hj hch
    have : (s.store p i v).load q j = s.load q j := by
      rw [hld q j, ite_eq_right (fun h => hne q k hq.hasLevel hk h.1.symm)]
    rw [this] at hch
    exact hc.linksUsed q k j c hq hk hj hch
  · intro q k q' k' j j' c hq hk hq' hk' hj hj' hch hch'
    have e1 : (s.store p i v).load q j = s.load q j := by
      rw [hld q j, ite_eq_right (fun h => hne q k hq.hasLevel hk h.1.symm)]
    have e2 : (s.store p i v).load q' j' = s.load q' j' := by
      rw [hld q' j', ite_eq_right (fun h => hne q' k' hq'.hasLevel hk' h.1.symm)]
    rw [e1] at hch
    rw [e2] at hch'
    exact hc.linkedOnce q k q' k' j j' c hq hk hq' hk' hj hj' hch hch'
  · intro q k hq j hj
    show WordOk len s k _
    rw [hld q j]
    split
    · rename_i h
      obtain ⟨rfl, rfl⟩ := h
      have := hc.lists.unique hq hp
      subst this
      exact hv
    · exact hc.word hq hj

/-- A store of the table descriptor of a used page no table links yet, into an empty entry of a
table of the tree, keeps `Core`. -/
theorem core_store_desc {len : Word} {s : State} (hc : Core len s) {p i l c : Nat}
    (hp : s.Live p (l + 1)) (hi : i < ENTRIES) (hcu : c ∈ s.us l)
    (hnl : NotLinked s c) :
    Core len (s.store p i (Fence.poolTableDesc s.poolIpa c)) := by
  have hpp : p < s.pages := by
    have := hc.lists.live_lt hp
    have := hc.shape.nextLe
    omega
  obtain ⟨hc0, hcn, hl3⟩ := hc.lists.mem (Or.inr hcu)
  have hcp : c < s.pages := by have := hc.shape.nextLe; omega
  have hch := State.child_desc hc.shape hc0 hcp
  have hld := fun q j =>
    State.load_store' hc.shape (p := p) (i := i) q j (Fence.poolTableDesc s.poolIpa c) hpp hi
  have hlev : ∀ k, s.HasLevel p k → k = l + 1 := fun k hk => hc.lists.unique hk hp.hasLevel
  refine ⟨hc.lists.store p i _, ?_, ?_, ?_⟩
  · intro q k j c' hq hk hj hch'
    show c' ∈ s.us (k - 1)
    change s.child ((s.store p i _).load q j) = some c' at hch'
    rw [hld q j] at hch'
    split at hch'
    · rename_i h
      obtain ⟨rfl, rfl⟩ := h
      rw [hch] at hch'
      cases hch'
      rw [hlev k hq.hasLevel]
      exact hcu
    · exact hc.linksUsed q k j c' hq hk hj hch'
  · intro q k q' k' j j' c' hq hk hq' hk' hj hj' h1 h2
    change s.child ((s.store p i _).load q j) = some c' at h1
    change s.child ((s.store p i _).load q' j') = some c' at h2
    rw [hld q j] at h1
    rw [hld q' j'] at h2
    split at h1 <;> split at h2
    · rename_i e1 e2
      obtain ⟨rfl, rfl⟩ := e1
      obtain ⟨rfl, rfl⟩ := e2
      exact ⟨rfl, rfl⟩
    · rename_i e1 e2
      obtain ⟨rfl, rfl⟩ := e1
      rw [hch] at h1
      cases h1
      exact absurd h2 (hnl q' k' j' hq' hk' hj')
    · rename_i e1 e2
      obtain ⟨rfl, rfl⟩ := e2
      rw [hch] at h2
      cases h2
      exact absurd h1 (hnl q k j hq hk hj)
    · exact hc.linkedOnce q k q' k' j j' c' hq hk hq' hk' hj hj' h1 h2
  · intro q k hq j hj
    show WordOk len s k _
    rw [hld q j]
    split
    · rename_i h
      obtain ⟨rfl, rfl⟩ := h
      rw [hlev k hq]
      exact Or.inr (Or.inl ⟨Nat.succ_pos l, c, Or.inr (Or.inr hcu), rfl⟩)
    · exact hc.word hq hj

/-! `alloc`. -/

theorem getD_modify {xs : Array (Array Nat)} {l : Nat} (hl : l < xs.size)
    (f : Array Nat → Array Nat) (k : Nat) :
    (xs.modify l f)[k]?.getD #[] = if l = k then f (xs[k]?.getD #[]) else xs[k]?.getD #[] := by
  rw [Array.getElem?_modify]
  by_cases h : l = k
  · subst h
    rw [Array.getElem?_eq_getElem hl]
    simp
  · simp [h]

theorem getD_setIfInBounds {xs : Array (Array Nat)} {l : Nat} (hl : l < xs.size) (y : Array Nat)
    (k : Nat) :
    (xs.setIfInBounds l y)[k]?.getD #[] = if l = k then y else xs[k]?.getD #[] := by
  rw [Array.getElem?_setIfInBounds]
  by_cases h : l = k
  · subst h
    simp [hl]
  · simp [h]

theorem back?_none {xs : Array Nat} (h : xs.back? = none) : xs = #[] := by
  rw [Array.back?_eq_getElem?, Array.getElem?_eq_none_iff] at h
  exact Array.eq_empty_of_size_eq_zero (by omega)

namespace State

/-- What `alloc` does: nothing, or it takes the last free page of the level, or the page at
`next`, moves it to the level's used list and zeroes it. -/
theorem alloc_cases (s : State) (l : Nat) :
    ((s.alloc l).2 = none ∧ (s.alloc l).1 = s ∧
      (s.free.size ≤ l ∨ (s.fr l = #[] ∧ s.pages ≤ s.next))) ∨
    ∃ c, (s.alloc l).2 = some c ∧ l < s.free.size ∧
      ((∃ ys, s.fr l = ys.push c ∧
          (s.alloc l).1 = ({ s with free := s.free.setIfInBounds l ys,
                                    used := s.used.modify l (·.push c) } : State).zero c) ∨
       (s.fr l = #[] ∧ c = s.next ∧ s.next < s.pages ∧
          (s.alloc l).1 = ({ s with next := s.next + 1,
                                    used := s.used.modify l (·.push c) } : State).zero c)) := by
  unfold alloc
  split
  · rename_i hfl
    exact Or.inl ⟨rfl, rfl, Or.inl (Array.getElem?_eq_none_iff.mp hfl)⟩
  · rename_i fl hfl
    have hl : l < s.free.size := by
      refine Decidable.byContradiction fun hc => ?_
      rw [Array.getElem?_eq_none (by omega)] at hfl
      cases hfl
    have hfr : s.fr l = fl := by simp [fr, hfl]
    cases hb : fl.back? with
    | some p =>
      obtain ⟨ys, rfl⟩ := Array.back?_eq_some_iff.mp hb
      refine Or.inr ⟨p, rfl, hl, Or.inl ⟨ys, hfr, ?_⟩⟩
      simp only [Array.pop_push]
    | none =>
      have he := back?_none hb
      subst he
      by_cases hn : s.next < s.pages
      · refine Or.inr ⟨s.next, by simp [hn], hl, Or.inr ⟨hfr, rfl, hn, by simp [hn]⟩⟩
      · exact Or.inl ⟨by simp [hn], by simp [hn], Or.inr ⟨hfr, by omega⟩⟩

theorem alloc_none {s s' : State} {l : Nat} (h : s.alloc l = (s', none)) :
    s' = s ∧ (s.free.size ≤ l ∨ (s.fr l = #[] ∧ s.pages ≤ s.next)) := by
  rcases alloc_cases s l with ⟨-, h1, h2⟩ | ⟨c, h2, -⟩
  · rw [h] at h1
    exact ⟨h1, h2⟩
  · rw [h] at h2
    cases h2

end State

theorem cnt_listed (s : State) (p : Nat) :
    s.listed p = ((s.fr 0).count p + (s.us 0).count p) + ((s.fr 1).count p + (s.us 1).count p) +
      ((s.fr 2).count p + (s.us 2).count p) := by
  unfold State.listed
  omega

/-- What `alloc` changes when it gives a page: the level's lists, `next` for a fresh page, and the
page's words, which become 0. -/
theorem alloc_effect {s s' : State} {l c : Nat} (hsh : s.Shape) (h : s.alloc l = (s', some c)) :
    l < LEVELS ∧ s'.Shape ∧
    (∀ k, s'.us k = if l = k then (s.us k).push c else s.us k) ∧
    (∀ q j, s'.load q j = if c = q then 0 else s.load q j) ∧
    s'.poolIpa = s.poolIpa ∧ s'.pages = s.pages ∧ s'.dropped = s.dropped ∧
    s'.relevelled = s.relevelled ∧ s'.batched = s.batched ∧
    ((∃ ys, s.fr l = ys.push c ∧ (∀ k, s'.fr k = if l = k then ys else s.fr k) ∧
        s'.next = s.next) ∨
     (s.fr l = #[] ∧ c = s.next ∧ s.next < s.pages ∧ (∀ k, s'.fr k = s.fr k) ∧
        s'.next = s.next + 1)) := by
  have hsz := hsh.freeSize
  have husz := hsh.usedSize
  rcases State.alloc_cases s l with ⟨h2, -⟩ | ⟨c', h2, hl, hcase⟩
  · rw [h] at h2
    cases h2
  rw [h] at h2
  cases h2
  rw [h] at hcase
  have hlu : l < s.used.size := by omega
  have hlL : l < LEVELS := by omega
  have hus : ∀ (t : State), t.used = s.used.modify l (·.push c) →
      ∀ k, t.us k = if l = k then (s.us k).push c else s.us k := by
    intro t ht k
    unfold State.us
    rw [ht]
    exact getD_modify hlu _ k
  rcases hcase with ⟨ys, hys, rfl⟩ | ⟨hfe, hcn, hn, rfl⟩
  · refine ⟨hlL, ?_, hus _ rfl, fun q j => State.load_zero _ c q j, rfl, rfl, rfl, rfl, rfl,
      Or.inl ⟨ys, hys, fun k => ?_, rfl⟩⟩
    · apply State.zero_shape
      exact ⟨hsh.pages, hsh.poolSize, hsh.pageSize, hsh.ipaAligned, hsh.ipaEnd, by simp [hsz],
        by simp [husz], hsh.nextPos, hsh.nextLe⟩
    show (s.free.setIfInBounds l ys)[k]?.getD #[] = _
    rw [getD_setIfInBounds hl]
    rfl
  · refine ⟨hlL, ?_, hus _ rfl, fun q j => State.load_zero _ c q j, rfl, rfl, rfl, rfl, rfl,
      Or.inr ⟨hfe, hcn, hn, fun _ => rfl, rfl⟩⟩
    apply State.zero_shape
    exact ⟨hsh.pages, hsh.poolSize, hsh.pageSize, hsh.ipaAligned, hsh.ipaEnd, hsz,
      by simp [husz], Nat.succ_pos _, hn⟩

theorem alloc_spec {len : Word} {s s' : State} {l c : Nat} (hc : Core len s)
    (h : s.alloc l = (s', some c)) :
    Core len s' ∧ l < LEVELS ∧ c ∈ s'.us l ∧ 0 < c ∧ c < s'.next ∧ s.next ≤ s'.next ∧
    (∀ k, c ∉ s.us k) ∧ NotLinked s' c ∧
    (∀ j, s'.load c j = 0) ∧ (∀ q j, q ≠ c → s'.load q j = s.load q j) ∧
    (∀ q k, s.HasLevel q k → s'.HasLevel q k) ∧ (∀ q k, s.Live q k → s'.Live q k) ∧
    (∀ q k, s'.Live q k → s.Live q k ∨ q = c) ∧
    s'.poolIpa = s.poolIpa ∧ s'.pages = s.pages ∧ s'.dropped = s.dropped ∧
    s'.relevelled = s.relevelled ∧ s'.batched = s.batched ∧
    (s.fr l = #[] → c = s.next ∧ s'.next = s.next + 1 ∧ ∀ k, s'.fr k = s.fr k) := by
  obtain ⟨hlL, hsh', hus, hld, hipa, hpages, hdr, hrl, hba, hcase⟩ := alloc_effect hc.shape h
  have hl0 := hc.lists
  have hmemus : ∀ q k, q ∈ s'.us k ↔ q ∈ s.us k ∨ (l = k ∧ q = c) := by
    intro q k
    rw [hus k]
    split
    · rename_i hk
      rw [Array.mem_push]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr ⟨hk, h⟩
      · rintro (h | ⟨-, h⟩)
        · exact Or.inl h
        · exact Or.inr h
    · rename_i hk
      constructor
      · exact Or.inl
      · rintro (h | ⟨h, -⟩)
        · exact h
        · exact absurd h hk
  -- Where `c` came from, and that no list of `s` uses it.
  have hcnot : ∀ k, c ∉ s.us k := by
    intro k hk
    rcases hcase with ⟨ys, hys, -, -⟩ | ⟨-, hcn, -, -, -⟩
    · have hf : c ∈ s.fr l := by rw [hys]; exact Array.mem_push.mpr (Or.inr rfl)
      exact (hl0.free_not_used hf).1 hk
    · exact (hl0.not_mem_of_ge (k := k) (by omega)).2 hk
  have hnext : s.next ≤ s'.next := by
    rcases hcase with ⟨-, -, -, hn⟩ | ⟨-, -, -, -, hn⟩ <;> omega
  -- The lists' counts.
  have hlisted : ∀ p, s'.listed p = if 0 < p ∧ p < s'.next then 1 else 0 := by
    intro p
    have hcnt : ∀ k, (s'.us k).count p = (s.us k).count p + if l = k ∧ c = p then 1 else 0 := by
      intro k
      rw [hus k]
      by_cases hk : l = k
      · simp only [hk, ite_true, Array.count_push, true_and]
        simp [beq_iff_eq]
      · simp [hk]
    rcases hcase with ⟨ys, hys, hfr, hn⟩ | ⟨hfe, hcn, hn, hfr, hn'⟩
    · have heq : s'.listed p = s.listed p := by
        have hf : ∀ k, (s'.fr k).count p + (if l = k ∧ c = p then 1 else 0) = (s.fr k).count p := by
          intro k
          rw [hfr k]
          by_cases hk : l = k
          · subst hk
            simp only [ite_true, true_and, hys, Array.count_push]
            simp [beq_iff_eq]
          · simp [hk]
        rw [cnt_listed, cnt_listed s, hcnt 0, hcnt 1, hcnt 2, ← hf 0, ← hf 1, ← hf 2]
        omega
      rw [heq, hl0.listed p, hn]
    · have hfc : ∀ k, (s'.fr k).count p = (s.fr k).count p := fun k => by rw [hfr k]
      have heq : s'.listed p = s.listed p + if c = p then 1 else 0 := by
        rw [cnt_listed, cnt_listed s, hcnt 0, hcnt 1, hcnt 2, hfc 0, hfc 1, hfc 2]
        rcases State.levels_cases hlL with rfl | rfl | rfl <;> by_cases hcp : c = p <;>
          simp [hcp] <;> omega
      rw [heq, hl0.listed p, hn']
      by_cases hcp : c = p
      · subst hcp
        simp [hcn, hc.shape.nextPos]
      · simp only [hcp, ite_false, Nat.add_zero]
        rw [hcn] at hcp
        by_cases h1 : 0 < p ∧ p < s.next
        · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, by omega⟩]
        · rw [ite_eq_right h1, ite_eq_right (by omega)]
  have hl' : s'.Lists := ⟨hsh', hlisted⟩
  have hcus : c ∈ s'.us l := (hmemus c l).mpr (Or.inr ⟨rfl, rfl⟩)
  obtain ⟨hc0, hcn', -⟩ := hl'.mem (Or.inr hcus)
  have hlive' : ∀ q k, s'.Live q k → s.Live q k ∨ q = c := by
    rintro q k (h | h)
    · exact Or.inl (Or.inl h)
    · rcases (hmemus q k).mp h with h | ⟨-, h⟩
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
  have hlive : ∀ q k, s.Live q k → s'.Live q k := by
    rintro q k (h | h)
    · exact Or.inl h
    · exact Or.inr ((hmemus q k).mpr (Or.inl h))
  have hfrmem : ∀ q k, q ∈ s.fr k → q ∈ s'.fr k ∨ q = c := by
    intro q k hq
    rcases hcase with ⟨ys, hys, hfr, -⟩ | ⟨-, -, -, hfr, -⟩
    · rw [hfr k]
      split
      · rename_i hk
        subst hk
        rw [hys, Array.mem_push] at hq
        rcases hq with hq | hq
        · exact Or.inl hq
        · exact Or.inr hq
      · exact Or.inl hq
    · rw [hfr k]
      exact Or.inl hq
  have hfrmem' : ∀ q k, q ∈ s'.fr k → q ∈ s.fr k := by
    intro q k hq
    rcases hcase with ⟨ys, hys, hfr, -⟩ | ⟨-, -, -, hfr, -⟩
    · rw [hfr k] at hq
      split at hq
      · rename_i hk
        subst hk
        rw [hys]
        exact Array.mem_push.mpr (Or.inl hq)
      · exact hq
    · rw [hfr k] at hq
      exact hq
  have hlev : ∀ q k, s.HasLevel q k → s'.HasLevel q k := by
    rintro q k (h | h | h)
    · exact Or.inl h
    · rcases hfrmem q k h with h' | hqc
      · exact Or.inr (Or.inl h')
      · rw [hqc] at h ⊢
        have hcl : s.HasLevel c l := by
          rcases hcase with ⟨ys, hys, -, -⟩ | ⟨-, hcn, -, -, -⟩
          · exact Or.inr (Or.inl (by rw [hys]; exact Array.mem_push.mpr (Or.inr rfl)))
          · exact absurd h (hl0.not_mem_of_ge (by omega)).1
        rw [hl0.unique (Or.inr (Or.inl h)) hcl]
        exact Or.inr (Or.inr hcus)
    · exact Or.inr (Or.inr ((hmemus q k).mpr (Or.inl h)))
  have hlev' : ∀ q k, s'.HasLevel q k → s.HasLevel q k ∨ q = c := by
    rintro q k (h | h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl (hfrmem' q k h)))
    · rcases (hmemus q k).mp h with h | ⟨-, h⟩
      · exact Or.inl (Or.inr (Or.inr h))
      · exact Or.inr h
  have hzero : ∀ j, s'.load c j = 0 := fun j => by rw [hld]; simp
  have hsame : ∀ q j, q ≠ c → s'.load q j = s.load q j := fun q j hq => by
    rw [hld, ite_eq_right (Ne.symm hq)]
  have hchild : ∀ d, s'.child d = s.child d := State.child_congr hipa hpages
  have hcore : Core len s' := by
    refine ⟨hl', ?_, ?_, ?_⟩
    · intro q k j c' hq hk hj hch
      rw [hchild] at hch
      have hqc : q ≠ c := by intro hqc; rw [hqc, hzero, State.child_zero] at hch; cases hch
      rw [hsame q j hqc] at hch
      exact (hmemus c' (k - 1)).mpr
        (Or.inl (hc.linksUsed q k j c' ((hlive' q k hq).resolve_right hqc) hk hj hch))
    · intro q k q' k' j j' c' hq hk hq' hk' hj hj' h1 h2
      rw [hchild] at h1 h2
      have hqc : q ≠ c := by intro e; rw [e, hzero, State.child_zero] at h1; cases h1
      have hqc' : q' ≠ c := by intro e; rw [e, hzero, State.child_zero] at h2; cases h2
      rw [hsame q j hqc] at h1
      rw [hsame q' j' hqc'] at h2
      exact hc.linkedOnce q k q' k' j j' c'
        ((hlive' q k hq).resolve_right hqc) hk ((hlive' q' k' hq').resolve_right hqc') hk' hj hj'
        h1 h2
    · intro q k hq j hj
      by_cases hqc : q = c
      · rw [hqc, hzero]
        exact Or.inl rfl
      · rw [hsame q j hqc]
        exact (hc.word ((hlev' q k hq).resolve_right hqc) hj).mono hlev hipa
  have hnl : NotLinked s' c := by
    intro q k j hq hk hj hch
    rw [hchild] at hch
    have hqc : q ≠ c := by intro e; rw [e, hzero, State.child_zero] at hch; cases hch
    rw [hsame q j hqc] at hch
    exact hcnot (k - 1) (hc.linksUsed q k j c ((hlive' q k hq).resolve_right hqc) hk hj hch)
  refine ⟨hcore, hlL, hcus, hc0, hcn', hnext, hcnot, hnl, hzero, hsame, hlev, hlive, hlive', hipa,
    hpages, hdr, hrl, hba, fun hfe => ?_⟩
  rcases hcase with ⟨ys, hys, -, -⟩ | ⟨-, hcn, -, hfr, hn⟩
  · rw [hys] at hfe
    exact absurd (congrArg Array.size hfe) (by simp)
  · exact ⟨hcn, hn, hfr⟩

/-! `leafTable`'s descent. -/

/-- One step of the descent that makes a table: `alloc`, then the store that links the new page. -/
theorem descend_step {len : Word} {va : Word} {l : Nat} {s : State} {page : Nat}
    (hl : l + 1 ≤ ROOT) (hc : Core len s) (hp : s.tableAt va (ROOT - (l + 1)) = some page)
    (hch : s.child (s.load page (Lane.index va (l + 1)).toNat) = none) {s1 : State} {c : Nat}
    (ha : s.alloc l = (s1, some c)) :
    Core len (s1.store page (Lane.index va (l + 1)).toNat (Fence.poolTableDesc s1.poolIpa c)) ∧
    Keeps s (s1.store page (Lane.index va (l + 1)).toNat (Fence.poolTableDesc s1.poolIpa c)) ∧
    Frame s (s1.store page (Lane.index va (l + 1)).toNat (Fence.poolTableDesc s1.poolIpa c)) ∧
    s.next ≤ s1.next ∧
    (∀ p k, s.HasLevel p k → s1.HasLevel p k) ∧
    s1.poolIpa = s.poolIpa ∧ s1.pages = s.pages ∧ s1.dropped = s.dropped ∧
    s1.relevelled = s.relevelled ∧ s1.batched = s.batched ∧
    (s1.store page (Lane.index va (l + 1)).toNat
      (Fence.poolTableDesc s1.poolIpa c)).tableAt va (ROOT - l) = some c ∧
    s1.HasLevel c l ∧
    (∀ j, (s1.store page (Lane.index va (l + 1)).toNat
      (Fence.poolTableDesc s1.poolIpa c)).load c j = 0) ∧
    (s.fr l = #[] → c = s.next ∧ s1.next = s.next + 1 ∧ ∀ k, s1.fr k = s.fr k) := by
  obtain ⟨hc1, hlL, hcu, hc0, hcn, hnext, hcnot, hnl, hzero, hsame, hlev, hlive, -, hipa, hpages,
    hdr, hrl, hba, hfresh⟩ := alloc_spec hc ha
  have hi := index_lt va (l + 1)
  have hlp : s.Live page (l + 1) := by
    have := State.tableAt_live hc va _ page (by omega) hp
    rwa [show ROOT - (ROOT - (l + 1)) = l + 1 by omega] at this
  have hpc : page ≠ c := by
    intro e
    rcases hlp with ⟨h0, -⟩ | hu
    · omega
    · exact hcnot (l + 1) (e ▸ hu)
  have hz : s1.load page (Lane.index va (l + 1)).toNat = 0 := by
    rw [hsame _ _ hpc]
    exact hc.zero_of_child hlp.hasLevel (Nat.succ_pos l) hi hch
  have hpn : page < s.next := hc.lists.live_lt hlp
  have hpp : page < s1.pages := by have := hc.shape.nextLe; omega
  have hld := fun q j =>
    State.load_store' hc1.shape (p := page) (i := (Lane.index va (l + 1)).toNat) q j
      (Fence.poolTableDesc s1.poolIpa c) hpp hi
  have hc2 := core_store_desc hc1 (hlive page _ hlp) hi hcu hnl
  have hk1 : Keeps s s1 := keeps_of_live hc hipa hpages fun q k j hq _ => by
    refine hsame q j fun e => ?_
    rcases hq with ⟨h0, -⟩ | hu
    · omega
    · exact hcnot k (e ▸ hu)
  have hk2 : Keeps s1 (s1.store page (Lane.index va (l + 1)).toNat
      (Fence.poolTableDesc s1.poolIpa c)) := keeps_of_live hc1 rfl rfl fun q k j _ hne => by
    rw [hld q j]
    split
    · rename_i e
      obtain ⟨rfl, rfl⟩ := e
      exact absurd hz hne
    · rfl
  have hk := hk1.trans hk2
  refine ⟨hc2, hk, ?_, hnext, hlev, hipa, hpages, hdr, hrl, hba, ?_, Or.inr (Or.inr hcu), ?_,
    hfresh⟩
  · intro q hq j
    have hq' : s1.next ≤ q := hq
    show (s1.store _ _ _).load q j = s.load q j
    rw [hld q j, ite_eq_right (fun e => by have := e.1; omega), hsame q j (by omega)]
  · have e : ROOT - l = ROOT - (l + 1) + 1 := by omega
    rw [e, State.tableAt_succ, hk.1 va _ page (by omega) hp, Option.bind_some,
      show ROOT - (ROOT - (l + 1)) = l + 1 by omega, hld, ite_eq_left ⟨rfl, rfl⟩]
    exact State.child_desc hc1.shape hc0 (by have := hc1.shape.nextLe; omega)
  · intro j
    rw [hld c j, ite_eq_right (fun e => hpc e.1), hzero]

/-- The descent from a table of `va`'s path keeps `Core`, every walk, every level, and every page
at or past its `next`, and ends at `va`'s leaf table. -/
theorem descend_spec {len : Word} (va : Word) :
    ∀ (l : Nat) (s : State) (page : Nat), l ≤ ROOT → Core len s →
    s.tableAt va (ROOT - l) = some page →
    Core len (leafTable.descend va s l page).1 ∧ Keeps s (leafTable.descend va s l page).1 ∧
    Frame s (leafTable.descend va s l page).1 ∧ s.next ≤ (leafTable.descend va s l page).1.next ∧
    (∀ p k, s.HasLevel p k → (leafTable.descend va s l page).1.HasLevel p k) ∧
    (leafTable.descend va s l page).1.poolIpa = s.poolIpa ∧
    (leafTable.descend va s l page).1.pages = s.pages ∧
    (leafTable.descend va s l page).1.dropped = s.dropped ∧
    (leafTable.descend va s l page).1.relevelled = s.relevelled ∧
    (leafTable.descend va s l page).1.batched = s.batched ∧
    ∀ p, (leafTable.descend va s l page).2 = some p →
      (leafTable.descend va s l page).1.tableAt va ROOT = some p := by
  intro l
  induction l with
  | zero =>
    intro s page _ hc hp
    have e : leafTable.descend va s 0 page = (s, some page) := rfl
    rw [e]
    refine ⟨hc, Keeps.refl s, Frame.refl s, Nat.le_refl _, fun _ _ h => h, rfl, rfl, rfl, rfl,
      rfl, ?_⟩
    intro p hp'
    cases hp'
    exact hp
  | succ l ih =>
    intro s page hl hc hp
    have htab : ∀ c, s.child (s.load page (Lane.index va (l + 1)).toNat) = some c →
        s.tableAt va (ROOT - l) = some c := by
      intro c h2
      have e : ROOT - l = ROOT - (l + 1) + 1 := by omega
      rw [e, State.tableAt_succ, hp, Option.bind_some,
        show ROOT - (ROOT - (l + 1)) = l + 1 by omega]
      exact h2
    simp only [leafTable.descend]
    cases hch : s.child (s.load page (Lane.index va (l + 1)).toNat) with
    | some c =>
      exact ih s c (by omega) hc (htab c hch)
    | none =>
      cases ha : s.alloc l with
      | mk s1 r1 =>
        cases r1 with
        | none =>
          obtain ⟨rfl, -⟩ := State.alloc_none ha
          exact ⟨hc, Keeps.refl _, Frame.refl _, Nat.le_refl _, fun _ _ h => h, rfl, rfl, rfl,
            rfl, rfl, fun p h => by cases h⟩
        | some c =>
          obtain ⟨hc2, hk, hfr, hnext, hlev, hipa, hpages, hdr, hrl, hba, htab2, -, -, -⟩ :=
            descend_step hl hc hp hch ha
          have hlev2 : ∀ p k, s.HasLevel p k →
              (s1.store page (Lane.index va (l + 1)).toNat
                (Fence.poolTableDesc s1.poolIpa c)).HasLevel p k := hlev
          obtain ⟨hc3, hk3, hfr3, hnext3, hlev3, hipa3, hpages3, hdr3, hrl3, hba3, hres⟩ :=
            ih _ c (by omega) hc2 htab2
          refine ⟨hc3, hk.trans hk3, hfr.trans hfr3 hnext3, Nat.le_trans hnext hnext3,
            fun p k h => hlev3 p k (hlev2 p k h), ?_, ?_, ?_, ?_, ?_, hres⟩
          · rw [hipa3]; exact hipa
          · rw [hpages3]; exact hpages
          · rw [hdr3]; exact hdr
          · rw [hrl3]; exact hrl
          · rw [hba3]; exact hba

/-- From an empty table, with no free page on the levels below, the descent takes `next`,
`next + 1`, ... for the levels `l - 1`, `l - 2`, ..., in that order. -/
theorem descend_fresh {len : Word} (va : Word) :
    ∀ (l : Nat) (s : State) (page : Nat), l ≤ ROOT → Core len s →
    s.tableAt va (ROOT - l) = some page → (∀ k, k < l → s.fr k = #[]) →
    (0 < l → s.load page (Lane.index va l).toNat = 0) → s.next + l ≤ s.pages →
    (leafTable.descend va s l page).1.next = s.next + l ∧
      ∀ j, j < l → (leafTable.descend va s l page).1.HasLevel (s.next + j) (l - 1 - j) := by
  intro l
  induction l with
  | zero =>
    intro s page _ _ _ _ _ _
    simp only [leafTable.descend]
    exact ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ l ih =>
    intro s page hl hc hp hfe hz hroom
    have hch : s.child (s.load page (Lane.index va (l + 1)).toNat) = none := by
      rw [hz (Nat.succ_pos l), State.child_zero]
    simp only [leafTable.descend, hch]
    cases ha : s.alloc l with
    | mk s1 r1 =>
      cases r1 with
      | none =>
        exfalso
        rcases (State.alloc_none ha).2 with h | ⟨-, h⟩
        · have := hc.shape.freeSize
          simp only [LEVELS, ROOT] at this hl
          omega
        · omega
      | some c =>
        obtain ⟨hc2, -, -, -, -, -, hpages, -, -, -, htab2, hcl, hz2, hfresh⟩ :=
          descend_step hl hc hp hch ha
        obtain ⟨hcn, hn1, hfr1⟩ := hfresh (hfe l (Nat.lt_succ_self l))
        have hlev3 := (descend_spec (len := len) va l _ c (by omega) hc2 htab2).2.2.2.2.1
        obtain ⟨ih1, ih2⟩ := ih _ c (by omega) hc2 htab2
          (fun k hk => by show s1.fr k = #[]; rw [hfr1 k]; exact hfe k (by omega))
          (fun _ => hz2 _) (by show s1.next + l ≤ s1.pages; omega)
        refine ⟨by rw [ih1]; show s1.next + l = s.next + (l + 1); omega, ?_⟩
        intro j hj
        rcases j with _ | j
        · rw [Nat.add_zero, ← hcn, show l + 1 - 1 - 0 = l by omega]
          exact hlev3 c l hcl
        · have := ih2 j (by omega)
          have hn2 : (s1.store page (Lane.index va (l + 1)).toNat
              (Fence.poolTableDesc s1.poolIpa c)).next = s.next + 1 := hn1
          rw [hn2] at this
          rw [show s.next + (j + 1) = s.next + 1 + j by omega,
            show l + 1 - 1 - (j + 1) = l - 1 - j by omega]
          exact this

/-! Clearing the tree, re-levelling, and the flags. -/

/-- The flags and the batch count are not part of the invariant. -/
theorem Core.flags {len : Word} {s : State} (hc : Core len s) (d r : Bool) (b : Nat) :
    Core len { s with dropped := d, relevelled := r, batched := b } :=
  ⟨⟨⟨hc.shape.pages, hc.shape.poolSize, hc.shape.pageSize, hc.shape.ipaAligned, hc.shape.ipaEnd,
    hc.shape.freeSize, hc.shape.usedSize, hc.shape.nextPos, hc.shape.nextLe⟩, hc.lists.listed⟩,
    hc.linksUsed, hc.linkedOnce, hc.pool⟩

theorem Inv.flags {len : Word} {s : State} (h : Inv len s) (d r : Bool) (b : Nat) :
    Inv len { s with dropped := d, relevelled := r, batched := b } :=
  (h.core.flags d r b).inv h.1.firstPath

/-- What `clear_all` leaves when the tree has a used page: an empty root, each used page moved to
its level's free list. -/
theorem clearAll_lists {s : State} (hsh : s.Shape) (h : ¬ s.used.all (·.isEmpty) = true) :
    (clearAll s).2 = .asid ∧
    (∀ k, (clearAll s).1.fr k = s.fr k ++ s.us k) ∧ (∀ k, (clearAll s).1.us k = #[]) ∧
    (clearAll s).1.next = s.next ∧
    (∀ q j, (clearAll s).1.load q j = if 0 = q then 0 else s.load q j) ∧
    (clearAll s).1.Shape ∧
    (clearAll s).1.poolIpa = s.poolIpa ∧ (clearAll s).1.pages = s.pages ∧
    (clearAll s).1.dropped = s.dropped ∧ (clearAll s).1.relevelled = s.relevelled ∧
    (clearAll s).1.batched = s.batched := by
  have hf := hsh.freeSize
  have hu := hsh.usedSize
  simp only [clearAll, h]
  refine ⟨rfl, fun k => ?_, fun k => ?_, rfl, fun q j => State.load_zero s 0 q j, ?_, rfl, rfl, rfl,
    rfl, rfl⟩
  · show (((s.zero 0).free.zip (s.zero 0).used).map fun (f, u) => f ++ u)[k]?.getD #[] = _
    by_cases hk : k < LEVELS
    · have h1 : k < (((s.zero 0).free.zip (s.zero 0).used).map fun (f, u) => f ++ u).size := by
        simp only [Array.size_map, Array.size_zip]
        show k < min s.free.size s.used.size
        omega
      rw [Array.getElem?_eq_getElem h1, Array.getElem_map, Array.getElem_zip]
      simp only [Option.getD_some, State.fr, State.us]
      rw [Array.getElem?_eq_getElem (by omega : k < s.free.size),
        Array.getElem?_eq_getElem (by omega : k < s.used.size)]
      rfl
    · rw [Array.getElem?_eq_none (by
          simp only [Array.size_map, Array.size_zip]
          show min s.free.size s.used.size ≤ k
          omega),
        State.fr_of_size hf (by omega), State.us_of_size hu (by omega)]
      rfl
  · show ((s.zero 0).used.map fun _ => #[])[k]?.getD #[] = #[]
    rw [Array.getElem?_map]
    cases (s.zero 0).used[k]? <;> rfl
  · have hz := State.zero_shape hsh 0
    exact ⟨hz.pages, hz.poolSize, hz.pageSize, hz.ipaAligned, hz.ipaEnd,
      by simp [State.zero, hf, hu], by simp [State.zero, hu], hz.nextPos, hz.nextLe⟩

/-- `clear_all` keeps `Core` and every page's level, and writes only the root. -/
theorem clearAll_spec {len : Word} {s : State} (hc : Core len s) :
    Core len (clearAll s).1 ∧ (∀ p k, (clearAll s).1.HasLevel p k ↔ s.HasLevel p k) ∧
    (clearAll s).1.next = s.next ∧ (∀ q j, q ≠ 0 → (clearAll s).1.load q j = s.load q j) ∧
    (clearAll s).1.poolIpa = s.poolIpa ∧ (clearAll s).1.pages = s.pages ∧
    (clearAll s).1.dropped = s.dropped ∧ (clearAll s).1.relevelled = s.relevelled ∧
    (clearAll s).1.batched = s.batched ∧
    (((clearAll s).2 = .none ∧ (clearAll s).1 = s) ∨
      ((clearAll s).2 = .asid ∧ ∀ q k, (clearAll s).1.Live q k → q = 0 ∧ k = ROOT)) := by
  by_cases h : s.used.all (·.isEmpty) = true
  · have he : clearAll s = (s, .none) := by simp [clearAll, h]
    rw [he]
    exact ⟨hc, fun _ _ => Iff.rfl, rfl, fun _ _ _ => rfl, rfl, rfl, rfl, rfl, rfl,
      Or.inl ⟨rfl, rfl⟩⟩
  obtain ⟨hop, hfr, hus, hnext, hld, hsh, hipa, hpages, hdr, hrl, hba⟩ :=
    clearAll_lists hc.shape h
  have hlev : ∀ p k, (clearAll s).1.HasLevel p k ↔ s.HasLevel p k := by
    intro p k
    unfold State.HasLevel
    rw [hfr k, hus k, Array.mem_append]
    simp
  have hlive : ∀ q k, (clearAll s).1.Live q k → q = 0 ∧ k = ROOT := by
    rintro q k (h | h)
    · exact h
    · rw [hus k] at h
      simp at h
  have hsame : ∀ q j, q ≠ 0 → (clearAll s).1.load q j = s.load q j := fun q j hq => by
    rw [hld, ite_eq_right (Ne.symm hq)]
  have hchild : ∀ d, (clearAll s).1.child d = s.child d := State.child_congr hipa hpages
  have hroot : ∀ j, (clearAll s).1.child ((clearAll s).1.load 0 j) = none := fun j => by
    rw [hld, ite_eq_left rfl, State.child_zero]
  refine ⟨⟨⟨hsh, fun p => ?_⟩, ?_, ?_, ?_⟩, hlev, hnext, hsame, hipa, hpages, hdr, hrl, hba,
    Or.inr ⟨hop, hlive⟩⟩
  · have h1 := hc.lists.listed p
    rw [cnt_listed] at h1
    rw [cnt_listed, hfr 0, hfr 1, hfr 2, hus 0, hus 1, hus 2, hnext]
    simp only [Array.count_append, Array.count_empty, Nat.add_zero]
    omega
  · intro q k j c hq hk hj hch
    obtain ⟨rfl, rfl⟩ := hlive q k hq
    rw [hroot] at hch
    cases hch
  · intro q k q' k' j j' c hq hk hq' hk' hj hj' h1 h2
    obtain ⟨rfl, rfl⟩ := hlive q k hq
    rw [hroot] at h1
    cases h1
  · intro q k hq j hj
    by_cases hq0 : q = 0
    · subst hq0
      rw [hld, ite_eq_left rfl]
      exact Or.inl rfl
    · rw [hsame q j hq0]
      exact (hc.word ((hlev q k).mp hq) hj).mono (fun c k h => (hlev c k).mpr h) hipa

/-- `relevel` keeps `Core`: an empty root and no page with a level. -/
theorem relevel_spec {len : Word} {s : State} (hc : Core len s) :
    Core len s.relevel ∧ s.relevel.next = 1 ∧ (∀ k, s.relevel.fr k = #[]) ∧
    (∀ q j, s.relevel.load q j = if 0 = q then 0 else s.load q j) ∧
    s.relevel.poolIpa = s.poolIpa ∧ s.relevel.pages = s.pages ∧ s.relevel.dropped = s.dropped ∧
    s.relevel.relevelled = true ∧ s.relevel.batched = s.batched ∧
    (∀ q k, s.relevel.HasLevel q k → q = 0 ∧ k = ROOT) := by
  have hf := hc.shape.freeSize
  have hu := hc.shape.usedSize
  have hfr : ∀ k, s.relevel.fr k = #[] := fun k => by
    show ((s.zero 0).free.map fun _ => #[])[k]?.getD #[] = #[]
    rw [Array.getElem?_map]
    cases (s.zero 0).free[k]? <;> rfl
  have hus : ∀ k, s.relevel.us k = #[] := fun k => by
    show ((s.zero 0).used.map fun _ => #[])[k]?.getD #[] = #[]
    rw [Array.getElem?_map]
    cases (s.zero 0).used[k]? <;> rfl
  have hld : ∀ q j, s.relevel.load q j = if 0 = q then 0 else s.load q j :=
    fun q j => State.load_zero s 0 q j
  have hlev : ∀ q k, s.relevel.HasLevel q k → q = 0 ∧ k = ROOT := by
    rintro q k (h | h | h)
    · exact h
    · rw [hfr k] at h
      simp at h
    · rw [hus k] at h
      simp at h
  have hz := State.zero_shape hc.shape 0
  have hfs : s.relevel.free.size = LEVELS := by simp [State.relevel, State.zero, hf]
  have hus' : s.relevel.used.size = LEVELS := by simp [State.relevel, State.zero, hu]
  have hsh : s.relevel.Shape := ⟨hz.pages, hz.poolSize, hz.pageSize, hz.ipaAligned, hz.ipaEnd,
    hfs, hus', Nat.one_pos, by show 1 ≤ s.pages; have := hc.shape.pages; omega⟩
  refine ⟨⟨⟨hsh, fun p => ?_⟩, ?_, ?_, ?_⟩, rfl, hfr, hld, rfl, rfl, rfl, rfl, rfl, hlev⟩
  · rw [cnt_listed, hfr 0, hfr 1, hfr 2, hus 0, hus 1, hus 2]
    show _ = if 0 < p ∧ p < 1 then 1 else 0
    simp only [Array.count_empty]
    rw [ite_eq_right (by omega)]
  · intro q k j c hq hk hj hch
    obtain ⟨rfl, rfl⟩ := hlev q k hq.hasLevel
    change s.relevel.child (s.relevel.load 0 j) = some c at hch
    rw [hld, ite_eq_left rfl, State.child_zero] at hch
    cases hch
  · intro q k q' k' j j' c hq hk hq' hk' hj hj' h1 h2
    obtain ⟨rfl, rfl⟩ := hlev q k hq.hasLevel
    change s.relevel.child (s.relevel.load 0 j) = some c at h1
    rw [hld, ite_eq_left rfl, State.child_zero] at h1
    cases h1
  · intro q k hq j hj
    obtain ⟨rfl, rfl⟩ := hlev q k hq
    rw [hld, ite_eq_left rfl]
    exact Or.inl rfl

/-! `leaf_table`: room for a path, then the descent. -/

/-- With `next = 1` no page but the root has a level, and the root is empty. -/
theorem empty_of_next_one {len : Word} {s : State} (hc : Core len s) (h1 : s.next = 1) :
    (∀ k, s.fr k = #[]) ∧ ∀ j, s.load 0 j = 0 := by
  constructor
  · intro k
    apply Array.eq_empty_of_size_eq_zero
    rcases Nat.eq_zero_or_pos (s.fr k).size with h0 | hpos
    · exact h0
    · exfalso
      have hm : (s.fr k)[0]'hpos ∈ s.fr k := Array.getElem_mem _
      have h2 := hc.lists.mem (Or.inl hm)
      omega
  · intro j
    by_cases hj : j < ENTRIES
    · rcases hc.word (Or.inl ⟨rfl, rfl⟩ : s.HasLevel 0 ROOT) hj with h | ⟨-, c, hcl, -⟩ | ⟨h, -⟩
      · exact h
      · obtain ⟨hlt, -, h0⟩ := hc.lists.level_lt hcl
        have := h0.mp (by omega)
        simp [ROOT] at this
      · simp [ROOT] at h
    · exact State.load_of_shape hc.shape (Or.inr (by omega))

/-- The state `leaf_table` descends from: unchanged, the tree dropped, or the pool re-levelled. -/
theorem mid_spec {len : Word} {s m : State} (hinv : Inv len s)
    (hmc : m = s ∨ m = { (clearAll s).1 with dropped := true } ∨
      ∃ x, (x = s ∨ x = { (clearAll s).1 with dropped := true }) ∧ m = x.relevel) :
    Core len m ∧ Frame s m ∧ m.poolIpa = s.poolIpa ∧ m.pages = s.pages ∧
    m.batched = s.batched ∧ (s.dropped = true → m.dropped = true) ∧
    (s.relevelled = true → m.relevelled = true) ∧
    (Keeps s m ∨ m.dropped = true ∨ m.relevelled = true) ∧
    ((m.next = 1 ∧ (m.relevelled = true ∨ ∀ p k, s.HasLevel p k → m.HasLevel p k)) ∨
      (ROOT < m.next ∧ m.FirstPath ∧ ∀ p k, s.HasLevel p k → m.HasLevel p k)) := by
  have hc := hinv.core
  have hfp := hinv.1.firstPath
  obtain ⟨hca, hlev, hnext, hsame, hipa, hpages, hdr, hrl, hba, -⟩ := clearAll_spec hc
  have hcd : Core len { (clearAll s).1 with dropped := true } :=
    hca.flags true (clearAll s).1.relevelled (clearAll s).1.batched
  have hfd : Frame s { (clearAll s).1 with dropped := true } := fun p hp i => by
    have hp' : (clearAll s).1.next ≤ p := hp
    rw [hnext] at hp'
    have := hc.shape.nextPos
    exact hsame p i (by omega)
  rcases hmc with rfl | rfl | ⟨x, hx, rfl⟩
  · refine ⟨hc, Frame.refl _, rfl, rfl, rfl, id, id, Or.inl (Keeps.refl _), ?_⟩
    rcases hfp.1 with h1 | h1
    · exact Or.inl ⟨h1, Or.inr fun _ _ h => h⟩
    · exact Or.inr ⟨h1, hfp, fun _ _ h => h⟩
  · refine ⟨hcd, hfd, hipa, hpages, hba, fun _ => rfl,
      fun h => by show (clearAll s).1.relevelled = true; rw [hrl]; exact h,
      Or.inr (Or.inl rfl), ?_⟩
    have hlev' : ∀ p k, s.HasLevel p k →
        ({ (clearAll s).1 with dropped := true } : State).HasLevel p k :=
      fun p k h => (hlev p k).mpr h
    rcases hfp.1 with h1 | h1
    · exact Or.inl ⟨by show (clearAll s).1.next = 1; rw [hnext, h1], Or.inr hlev'⟩
    · refine Or.inr ⟨by show ROOT < (clearAll s).1.next; rw [hnext]; exact h1, ⟨?_, ?_⟩, hlev'⟩
      · right
        show ROOT < (clearAll s).1.next
        rw [hnext]
        exact h1
      · intro p hp hp3 hpn
        exact hlev' p _ (hfp.2 p hp hp3 (by rw [← hnext]; exact hpn))
  · have hcx : Core len x := by rcases hx with rfl | rfl <;> assumption
    obtain ⟨hcr, hn1, hfr, hld, hipa', hpages', hdr', hrl', hba', -⟩ := relevel_spec hcx
    have hxs : ∀ q j, q ≠ 0 → x.load q j = s.load q j := by
      rcases hx with rfl | rfl
      · exact fun _ _ _ => rfl
      · exact hsame
    have hxf : x.poolIpa = s.poolIpa ∧ x.pages = s.pages ∧ x.batched = s.batched ∧
        (s.dropped = true → x.dropped = true) := by
      rcases hx with rfl | rfl
      · exact ⟨rfl, rfl, rfl, id⟩
      · exact ⟨hipa, hpages, hba, fun _ => rfl⟩
    refine ⟨hcr, fun p hp i => ?_, by rw [hipa', hxf.1], by rw [hpages', hxf.2.1],
      by rw [hba', hxf.2.2.1], fun h => by rw [hdr']; exact hxf.2.2.2 h, fun _ => hrl',
      Or.inr (Or.inr hrl'), Or.inl ⟨hn1, Or.inl hrl'⟩⟩
    rw [hn1] at hp
    rw [hld, ite_eq_right (by omega), hxs p i (by omega)]

/-- A drop for room drops the tree, or changes nothing. -/
theorem dropForRoom_eq (s : State) :
    s.dropForRoom = s ∨ s.dropForRoom = { (clearAll s).1 with dropped := true } := by
  unfold State.dropForRoom
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- `leaf_table` re-levels the pool and stops, or descends from a state `va`'s path fits in: the
state as it was, or the tree dropped for room. -/
theorem leafTable_cases (s : State) (va : Word) :
    (s.relevels va = true ∧ leafTable s va = (s.dropForRoom.relevel, .relevelled)) ∨
    (s.relevels va = false ∧ ∃ m, (m = s ∨ m = { (clearAll s).1 with dropped := true }) ∧
      m.fits (m.missing va) = true ∧
      leafTable s va = leafTable.found (leafTable.descend va m ROOT 0)) := by
  have e : leafTable s va =
      if s.fits (s.missing va) = true then leafTable.found (leafTable.descend va s ROOT 0)
      else if s.dropForRoom.fits (s.dropForRoom.missing va) = true then
        leafTable.found (leafTable.descend va s.dropForRoom ROOT 0)
      else (s.dropForRoom.relevel, .relevelled) := rfl
  by_cases h1 : s.fits (s.missing va) = true
  · refine Or.inr ⟨by simp [State.relevels, h1], s, Or.inl rfl, h1, ?_⟩
    rw [e, ite_eq_left h1]
  · by_cases h2 : s.dropForRoom.fits (s.dropForRoom.missing va) = true
    · refine Or.inr ⟨by simp [State.relevels, h2], s.dropForRoom, dropForRoom_eq s, h2, ?_⟩
      rw [e, ite_eq_right h1, ite_eq_left h2]
    · refine Or.inl ⟨by simp [State.relevels, h1, h2], ?_⟩
      rw [e, ite_eq_right h1, ite_eq_right h2]

theorem found_fst (t : State × Option Nat) : (leafTable.found t).1 = t.1 := by
  obtain ⟨s, _ | p⟩ := t <;> rfl

theorem found_table {t : State × Option Nat} {p : Nat}
    (h : (leafTable.found t).2 = .table p) : t.2 = some p := by
  obtain ⟨s, _ | q⟩ := t
  · cases h
  · exact congrArg some (Leaf.table.inj h)

theorem leafTable_spec {len : Word} {s : State} (va : Word) (hinv : Inv len s) :
    Core len (leafTable s va).1 ∧ (leafTable s va).1.FirstPath ∧ Frame s (leafTable s va).1 ∧
    Kept s (leafTable s va).1 ∧
    (leafTable s va).1.poolIpa = s.poolIpa ∧ (leafTable s va).1.pages = s.pages ∧
    (leafTable s va).1.batched = s.batched ∧
    (s.dropped = true → (leafTable s va).1.dropped = true) ∧
    (s.relevelled = true → (leafTable s va).1.relevelled = true) ∧
    (Keeps s (leafTable s va).1 ∨ (leafTable s va).1.dropped = true ∨
      (leafTable s va).1.relevelled = true) ∧
    (∀ p, (leafTable s va).2 = .table p → (leafTable s va).1.tableAt va ROOT = some p) := by
  have hc := hinv.core
  have hfp := hinv.1.firstPath
  rcases leafTable_cases s va with ⟨-, hm⟩ | ⟨-, m, hmc, -, hm⟩
  · -- It re-levelled the pool and stopped.
    rw [hm]
    obtain ⟨hcr, hfr, hipa, hpages, hba, hdr, hrl, hkm, -⟩ := mid_spec hinv
      (Or.inr (Or.inr ⟨s.dropForRoom, dropForRoom_eq s, rfl⟩))
    refine ⟨hcr, ⟨Or.inl rfl, fun p hp _ hpn => ?_⟩, hfr, fun p k hp => ?_, hipa, hpages, hba,
      hdr, hrl, hkm, fun p h => nomatch h⟩
    · have hpn' : p < 1 := hpn
      omega
    · by_cases hp0 : p = 0
      · obtain ⟨-, -, h0p⟩ := hc.lists.level_lt hp
        rw [hp0, h0p.mp hp0]
        exact Or.inl (Or.inl ⟨rfl, rfl⟩)
      · have hn : s.dropForRoom.relevel.next ≤ p := by
          show 1 ≤ p
          omega
        exact Or.inr ⟨rfl, hn, hfr p hn⟩
  replace hmc : m = s ∨ m = { (clearAll s).1 with dropped := true } ∨
      ∃ x, (x = s ∨ x = { (clearAll s).1 with dropped := true }) ∧ m = x.relevel :=
    hmc.elim Or.inl fun h => Or.inr (Or.inl h)
  rw [hm, found_fst]
  obtain ⟨hcm, hfm, hipa, hpages, hba, hdr, hrl, hkm, hnm⟩ := mid_spec hinv hmc
  have h0 : m.tableAt va (ROOT - ROOT) = some 0 := rfl
  obtain ⟨hcr, hkr, hfr, hnext, hlev, hipa', hpages', hdr', hrl', hba', hres⟩ :=
    descend_spec (len := len) va ROOT m 0 (Nat.le_refl _) hcm h0
  -- From an empty pool the descent makes pages 1, 2 and 3.
  have hfresh : m.next = 1 →
      (leafTable.descend va m ROOT 0).1.next = 4 ∧
        ∀ p, 0 < p → p ≤ ROOT → (leafTable.descend va m ROOT 0).1.HasLevel p (ROOT - p) := by
    intro h1
    obtain ⟨hfe, hz⟩ := empty_of_next_one hcm h1
    obtain ⟨hn, hl⟩ := descend_fresh (len := len) va ROOT m 0 (Nat.le_refl _) hcm h0
      (fun k _ => hfe k) (fun _ => hz _) (by have := hcm.shape.pages; rw [h1]; omega)
    refine ⟨by rw [hn, h1]; rfl, fun p hp hp3 => ?_⟩
    have := hl (p - 1) (by simp only [ROOT] at hp3 ⊢; omega)
    rw [h1, show 1 + (p - 1) = p by omega, show ROOT - 1 - (p - 1) = ROOT - p by omega] at this
    exact this
  have hfpr : (leafTable.descend va m ROOT 0).1.FirstPath := by
    rcases hnm with ⟨h1, -⟩ | ⟨h3, hfpm, -⟩
    · obtain ⟨hn, hl⟩ := hfresh h1
      exact ⟨Or.inr (by rw [hn]; decide), fun p hp hp3 _ => hl p hp hp3⟩
    · exact ⟨Or.inr (by omega), fun p hp hp3 _ => hlev p _ (hfpm.2 p hp hp3 (by omega))⟩
  refine ⟨hcr, hfpr, hfm.trans hfr hnext, ?_, by rw [hipa', hipa], by rw [hpages', hpages],
    by rw [hba', hba], fun h => by rw [hdr']; exact hdr h, fun h => by rw [hrl']; exact hrl h,
    ?_, fun p hp => hres p (found_table hp)⟩
  · intro p k hp
    rcases hnm with ⟨h1, hrel | hkeep⟩ | ⟨-, -, hkeep⟩
    · obtain ⟨hn, hl⟩ := hfresh h1
      by_cases hpn : p < (leafTable.descend va m ROOT 0).1.next
      · left
        rw [hn] at hpn
        obtain ⟨hps, -, h0p⟩ := hc.lists.level_lt hp
        by_cases hp0 : p = 0
        · rw [hp0, h0p.mp hp0]
          exact Or.inl ⟨rfl, rfl⟩
        · have hk := hc.lists.unique hp (hfp.2 p (by omega) (by simp only [ROOT]; omega) hps)
          rw [hk]
          exact hl p (by omega) (by simp only [ROOT]; omega)
      · right
        exact ⟨by rw [hrl']; exact hrel, by omega, (hfm.trans hfr hnext) p (by omega)⟩
    · exact Or.inl (hlev p k (hkeep p k hp))
    · exact Or.inl (hlev p k (hkeep p k hp))
  · rcases hkm with hk | hd | hr
    · exact Or.inl (hk.trans hkr)
    · exact Or.inr (Or.inl (by rw [hdr']; exact hd))
    · exact Or.inr (Or.inr (by rw [hrl']; exact hr))

/-! The fill. -/

/-- `s'` differs from `s` in its pool words and its batch count only. -/
def PoolOnly (s s' : State) : Prop :=
  s'.poolIpa = s.poolIpa ∧ s'.pages = s.pages ∧ s'.next = s.next ∧ s'.free = s.free ∧
    s'.used = s.used ∧ s'.dropped = s.dropped ∧ s'.relevelled = s.relevelled

theorem PoolOnly.refl (s : State) : PoolOnly s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem PoolOnly.store {s u : State} (h : PoolOnly s u) (p i : Nat) (v : Word) :
    PoolOnly s (u.store p i v) := h

theorem PoolOnly.hasLevel {s u : State} (h : PoolOnly s u) (p k : Nat) :
    u.HasLevel p k ↔ s.HasLevel p k := by
  unfold State.HasLevel State.fr State.us
  rw [h.2.2.2.1, h.2.2.2.2.1]

theorem PoolOnly.live {s u : State} (h : PoolOnly s u) (p k : Nat) : u.Live p k ↔ s.Live p k := by
  unfold State.Live State.us
  rw [h.2.2.2.2.1]

theorem PoolOnly.firstPath {s u : State} (h : PoolOnly s u) (hf : s.FirstPath) : u.FirstPath := by
  refine ⟨by rw [h.2.2.1]; exact hf.1, fun p hp hp3 hpn => (h.hasLevel p _).mpr ?_⟩
  exact hf.2 p hp hp3 (by rw [← h.2.2.1]; exact hpn)

theorem foldl_inv {α β : Type} (P : β → Prop) (f : β → α → β) :
    ∀ (xs : List α) (b : β), P b → (∀ b x, x ∈ xs → P b → P (f b x)) → P (xs.foldl f b)
  | [], _, hb, _ => hb
  | x :: xs, b, hb, hf =>
    foldl_inv P f xs (f b x) (hf b x (by simp) hb) fun b y hy => hf b y (by simp [hy])

/-- `fill_group` writes `leaf_attr` leaves into empty entries of one leaf table. -/
theorem fillGroup_spec {len : Word} (mem : Word → Option Word) (table : Word) {s : State}
    {page i : Nat} (hc : Core len s) (hp : s.HasLevel page 0) (hi : i < ENTRIES) :
    Core len (fillGroup mem len table page i s).1 ∧
    PoolOnly s (fillGroup mem len table page i s).1 ∧
    (∀ q j, q ≠ page → (fillGroup mem len table page i s).1.load q j = s.load q j) ∧
    (∀ j, s.load page j ≠ 0 →
      (fillGroup mem len table page i s).1.load page j = s.load page j) := by
  unfold fillGroup
  apply foldl_inv (fun t : State × Nat => Core len t.1 ∧ PoolOnly s t.1 ∧
    (∀ q j, q ≠ page → t.1.load q j = s.load q j) ∧
    (∀ j, s.load page j ≠ 0 → t.1.load page j = s.load page j))
  · exact ⟨hc, PoolOnly.refl s, fun _ _ _ => rfl, fun _ _ => rfl⟩
  · rintro ⟨u, n⟩ j hj h
    obtain ⟨hcu, hu, hq, hpj⟩ : Core len u ∧ PoolOnly s u ∧
      (∀ q j, q ≠ page → u.load q j = s.load q j) ∧
      (∀ j, s.load page j ≠ 0 → u.load page j = s.load page j) := h
    have hj512 : j < ENTRIES := by
      rw [List.mem_range'_1] at hj
      simp only [ENTRIES, BATCH] at hi hj ⊢
      omega
    have hpu : u.HasLevel page 0 := (hu.hasLevel page 0).mpr hp
    have hpp : page < u.pages := by
      have := (hcu.lists.level_lt hpu).1
      have := hcu.shape.nextLe
      omega
    simp only []
    split
    · exact ⟨hcu, hu, hq, hpj⟩
    · rename_i hcond
      split
      · exact ⟨hcu, hu, hq, hpj⟩
      · split
        · rename_i d _ hd
          have hld := fun q j' => State.load_store' hcu.shape q j' d hpp hj512
          refine ⟨core_store_leaf hcu hpu hj512 (Or.inr (Or.inr ⟨rfl, _, hd⟩)), hu.store _ _ _,
            fun q j' hqp => ?_, fun j' hj' => ?_⟩
          · rw [hld, ite_eq_right (fun h => hqp h.1.symm)]
            exact hq q j' hqp
          · rw [hld]
            split
            · rename_i e2
              obtain ⟨-, rfl⟩ := e2
              have hv : u.load page j &&& Lane.VALID = 0 := by
                simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, not_or,
                  Decidable.not_not] at hcond
                exact hcond.2
              have h0 := (hcu.word hpu hj512).eq_zero_of_invalid hv
              rw [hpj j hj'] at h0
              exact absurd h0 hj'
            · exact hpj j' hj'
        · exact ⟨hcu, hu, hq, hpj⟩

theorem leafEntry_va {mem : Word → Option Word} {pgd va : Word} {t : Word × Word}
    (h : Lane.leafEntry mem pgd va = some t) : va >>> VA_BITS = 0 := by
  unfold Lane.leafEntry at h
  split at h
  · cases h
  · rename_i hva
    simpa [VA_BITS] using hva

/-- Everything about one fill: the invariant, the levels, the pages it writes, and what it
removes or changes of the walks. -/
theorem fill_spec {len : Word} {s s' : State} {r : Fill} (mem : Word → Option Word)
    (pgd va : Word) (a : Access) (hinv : Inv len s)
    (hf : fill mem len pgd va a s = (s', r)) :
    Inv len s' ∧ Kept s s' ∧ Frame s s' ∧ s'.poolIpa = s.poolIpa ∧ s'.pages = s.pages ∧
    (s.dropped = true → s'.dropped = true) ∧ (s.relevelled = true → s'.relevelled = true) ∧
    (∀ va' n p, n ≤ ROOT → s.tableAt va' n = some p →
      s'.tableAt va' n = some p ∨ s'.dropped = true ∨ s'.relevelled = true) ∧
    (∀ va' d, s.leafOf va' = some d →
      s'.leafOf va' = some d ∨ r = .upgraded (va' &&& ~~~(Lane.PAGE - 1)) ∨
        s'.dropped = true ∨ s'.relevelled = true) := by
  have hc := hinv.core
  have hnone : s' = s → Inv len s' ∧ Kept s s' ∧ Frame s s' ∧ s'.poolIpa = s.poolIpa ∧
      s'.pages = s.pages ∧ (s.dropped = true → s'.dropped = true) ∧
      (s.relevelled = true → s'.relevelled = true) ∧
      (∀ va' n p, n ≤ ROOT → s.tableAt va' n = some p →
        s'.tableAt va' n = some p ∨ s'.dropped = true ∨ s'.relevelled = true) ∧
      (∀ va' d, s.leafOf va' = some d →
        s'.leafOf va' = some d ∨ r = .upgraded (va' &&& ~~~(Lane.PAGE - 1)) ∨
          s'.dropped = true ∨ s'.relevelled = true) := by
    rintro rfl
    exact ⟨hinv, fun _ _ h => Or.inl h, Frame.refl _, rfl, rfl, id, id,
      fun _ _ _ _ h => Or.inl h, fun _ _ h => Or.inl h⟩
  unfold fill at hf
  cases hle : Lane.leafEntry mem pgd va with
  | none =>
    rw [hle] at hf
    simp only [Prod.mk.injEq] at hf
    obtain ⟨rfl, rfl⟩ := hf
    exact hnone rfl
  | some te =>
  obtain ⟨table, e⟩ := te
  rw [hle] at hf
  have hva := leafEntry_va hle
  dsimp only at hf
  cases hwant : (Lane.leafAttr (Lane.kernelLeaf len e)).filter
    (fun _ => (Lane.kernelLeaf len e).allows a) with
  | none =>
    rw [hwant] at hf
    simp only [Prod.mk.injEq] at hf
    obtain ⟨rfl, rfl⟩ := hf
    exact hnone rfl
  | some want =>
  rw [hwant] at hf
  have hwok : Lane.leafAttr (Lane.kernelLeaf len e) = some want :=
    (Option.filter_eq_some_iff.mp hwant).1
  have hspec := leafTable_spec va hinv
  cases hlt : leafTable s va with
  | mk s1 r1 =>
  rw [hlt] at hspec hf
  dsimp only at hspec
  obtain ⟨hcl, hfpl, hfrl, hkl, hipal, hpagesl, hbal, hdrl, hrll, hcovl, hresl⟩ := hspec
  -- A fill that got no leaf table: the re-levelling fill, or one refused a page.
  have hstop : s' = s1 → Inv len s' ∧ Kept s s' ∧ Frame s s' ∧ s'.poolIpa = s.poolIpa ∧
      s'.pages = s.pages ∧ (s.dropped = true → s'.dropped = true) ∧
      (s.relevelled = true → s'.relevelled = true) ∧
      (∀ va' n p, n ≤ ROOT → s.tableAt va' n = some p →
        s'.tableAt va' n = some p ∨ s'.dropped = true ∨ s'.relevelled = true) ∧
      (∀ va' d, s.leafOf va' = some d →
        s'.leafOf va' = some d ∨ r = .upgraded (va' &&& ~~~(Lane.PAGE - 1)) ∨
          s'.dropped = true ∨ s'.relevelled = true) := by
    rintro rfl
    refine ⟨hcl.inv hfpl, hkl, hfrl, hipal, hpagesl, hdrl, hrll, fun va' n p hn h => ?_,
      fun va' d h => ?_⟩
    · rcases hcovl with hk | hd | hr
      · exact Or.inl (hk.1 va' n p hn h)
      · exact Or.inr (Or.inl hd)
      · exact Or.inr (Or.inr hr)
    · rcases hcovl with hk | hd | hr
      · exact Or.inl (hk.2 va' d h)
      · exact Or.inr (Or.inr (Or.inl hd))
      · exact Or.inr (Or.inr (Or.inr hr))
  cases r1 with
  | relevelled =>
    simp only [Prod.mk.injEq] at hf
    exact hstop hf.1.symm
  | full =>
    simp only [Prod.mk.injEq] at hf
    exact hstop hf.1.symm
  | table page =>
  simp only [] at hf
  have hpt : s1.tableAt va ROOT = some page := hresl page rfl
  have hlp : s1.Live page 0 := State.tableAt_live hcl va ROOT page (Nat.le_refl _) hpt
  have hp0 : s1.HasLevel page 0 := hlp.hasLevel
  have hpn : page < s1.next := hcl.lists.live_lt hlp
  have hpp : page < s1.pages := by have := hcl.shape.nextLe; omega
  have hi := index_lt va 0
  have hld2 := fun q j =>
    State.load_store' hcl.shape (p := page) (i := (Lane.index va 0).toNat) q j want hpp hi
  have hc2 := core_store_leaf hcl hp0 hi (Or.inr (Or.inr ⟨rfl, e, hwok⟩))
  obtain ⟨hc3, hpo3, hq3, hpj3⟩ := fillGroup_spec (len := len) mem table hc2
    ((PoolOnly.store (PoolOnly.refl s1) _ _ _).hasLevel page 0 |>.mpr hp0) hi
  generalize hfg : fillGroup mem len table page (Lane.index va 0).toNat
    (s1.store page (Lane.index va 0).toNat want) = g at hf hc3 hpo3 hq3 hpj3
  obtain ⟨s3, n⟩ := g
  simp only at hc3 hpo3 hq3 hpj3 hf
  have hpo : PoolOnly s1 s3 := hpo3
  -- The state the fill ends in.
  have hc4 : Core len { s3 with batched := s3.batched + n } :=
    hc3.flags s3.dropped s3.relevelled (s3.batched + n)
  have hpo4 : PoolOnly s1 { s3 with batched := s3.batched + n } := hpo
  have hq4 : ∀ q j, q ≠ page → s3.load q j = s1.load q j := fun q j hq => by
    rw [hq3 q j hq, hld2, ite_eq_right (fun h => hq h.1.symm)]
  have hinv4 : Inv len { s3 with batched := s3.batched + n } := hc4.inv (hpo4.firstPath hfpl)
  have hfr4 : Frame s1 { s3 with batched := s3.batched + n } := fun p hp j => by
    have hn : s3.next = s1.next := hpo.2.2.1
    have hp' : s3.next ≤ p := hp
    exact hq4 p j (by omega)
  have htab4 : ∀ va' n', n' ≤ ROOT →
      ({ s3 with batched := s3.batched + n } : State).tableAt va' n' = s1.tableAt va' n' :=
    fun va' => tableAt_eq_of_tables (s' := { s3 with batched := s3.batched + n }) hcl hpo.1
      hpo.2.1 (fun p k j hl hk => hq4 p j (fun e => by
      rw [e] at hl
      have := hcl.lists.unique hl.hasLevel hp0
      omega)) va'
  have hleaf : ∀ va' d, s.leafOf va' = some d →
      ({ s3 with batched := s3.batched + n } : State).leafOf va' = some d ∨
      (s1.load page (Lane.index va 0).toNat &&& Lane.VALID ≠ 0 ∧
        va' &&& ~~~(Lane.PAGE - 1) = va &&& ~~~(Lane.PAGE - 1)) ∨
      s1.dropped = true ∨ s1.relevelled = true := by
    intro va' d hd
    rcases hcovl with hk | hdr | hrl
    · have h1 := hk.2 va' d hd
      obtain ⟨hva', p', hp', hd', hv⟩ := State.leafOf_eq_some h1
      by_cases hslot : p' = page ∧ (Lane.index va' 0).toNat = (Lane.index va 0).toNat
      · right
        left
        obtain ⟨rfl, hidx⟩ := hslot
        refine ⟨by rw [← hidx, hd']; exact hv, ?_⟩
        have hinj := tableAt_inj hcl va' va ROOT p' (Nat.le_refl _) hp' hpt
        exact page_eq_of_index hva' hva (hinj 0 (by decide)) (hinj 1 (by decide))
          (hinj 2 (by decide)) (BitVec.eq_of_toNat_eq hidx)
      · left
        have hne : s3.load p' (Lane.index va' 0).toNat = s1.load p' (Lane.index va' 0).toNat := by
          by_cases hpp' : p' = page
          · rw [hpp'] at hslot hd' ⊢
            have hidx : (Lane.index va' 0).toNat ≠ (Lane.index va 0).toNat :=
              fun h => hslot ⟨rfl, h⟩
            have h2 : (s1.store page (Lane.index va 0).toNat want).load page
                (Lane.index va' 0).toNat = s1.load page (Lane.index va' 0).toNat := by
              rw [hld2, ite_eq_right (fun h => hidx h.2.symm)]
            rw [hpj3 _ (by rw [h2, hd']; intro h0; rw [h0] at hv; exact hv rfl), h2]
          · exact hq4 p' _ hpp'
        have hv4 : ({ s3 with batched := s3.batched + n } : State).load p'
            (Lane.index va' 0).toNat &&& Lane.VALID ≠ 0 := by
          show s3.load p' _ &&& _ ≠ 0
          rw [hne, hd']
          exact hv
        rw [State.leafOf_of hva' (by rw [htab4 va' ROOT (Nat.le_refl _)]; exact hp') hv4]
        show some (s3.load p' _) = some d
        rw [hne, hd']
    · exact Or.inr (Or.inr (Or.inl hdr))
    · exact Or.inr (Or.inr (Or.inr hrl))
  have hdr4 : ({ s3 with batched := s3.batched + n } : State).dropped = s1.dropped :=
    hpo.2.2.2.2.2.1
  have hrl4 : ({ s3 with batched := s3.batched + n } : State).relevelled = s1.relevelled :=
    hpo.2.2.2.2.2.2
  have hcommon : Inv len { s3 with batched := s3.batched + n } ∧
      Kept s { s3 with batched := s3.batched + n } ∧
      Frame s { s3 with batched := s3.batched + n } ∧
      ({ s3 with batched := s3.batched + n } : State).poolIpa = s.poolIpa ∧
      ({ s3 with batched := s3.batched + n } : State).pages = s.pages ∧
      (s.dropped = true → ({ s3 with batched := s3.batched + n } : State).dropped = true) ∧
      (s.relevelled = true → ({ s3 with batched := s3.batched + n } : State).relevelled = true) ∧
      (∀ va' n' p, n' ≤ ROOT → s.tableAt va' n' = some p →
        ({ s3 with batched := s3.batched + n } : State).tableAt va' n' = some p ∨
        ({ s3 with batched := s3.batched + n } : State).dropped = true ∨
        ({ s3 with batched := s3.batched + n } : State).relevelled = true) := by
    refine ⟨hinv4, fun p k hp => ?_, hfrl.trans hfr4 (Nat.le_of_eq hpo.2.2.1.symm),
      by rw [← hipal]; exact hpo.1, by rw [← hpagesl]; exact hpo.2.1,
      fun h => by rw [hdr4]; exact hdrl h, fun h => by rw [hrl4]; exact hrll h,
      fun va' n' p hn h => ?_⟩
    · rcases hkl p k hp with h | ⟨hr, hpn', hld⟩
      · exact Or.inl ((hpo4.hasLevel p k).mpr h)
      · refine Or.inr ⟨by rw [hrl4]; exact hr, by show s3.next ≤ p; rw [hpo.2.2.1]; exact hpn',
          fun j => ?_⟩
        rw [← hld j]
        exact hq4 p j (by omega)
    · rw [htab4 va' n' hn, hdr4, hrl4]
      rcases hcovl with hk | hd | hr
      · exact Or.inl (hk.1 va' n' p hn h)
      · exact Or.inr (Or.inl hd)
      · exact Or.inr (Or.inr hr)
  split at hf
  · rename_i hold
    simp only [Prod.mk.injEq] at hf
    obtain ⟨rfl, rfl⟩ := hf
    refine ⟨hcommon.1, hcommon.2.1, hcommon.2.2.1, hcommon.2.2.2.1, hcommon.2.2.2.2.1,
      hcommon.2.2.2.2.2.1, hcommon.2.2.2.2.2.2.1, hcommon.2.2.2.2.2.2.2, fun va' d hd => ?_⟩
    rcases hleaf va' d hd with h | ⟨-, he⟩ | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (by rw [he]))
    · exact Or.inr (Or.inr (Or.inl (by rw [hdr4]; exact h)))
    · exact Or.inr (Or.inr (Or.inr (by rw [hrl4]; exact h)))
  · rename_i hold
    simp only [Prod.mk.injEq] at hf
    obtain ⟨rfl, rfl⟩ := hf
    refine ⟨hcommon.1, hcommon.2.1, hcommon.2.2.1, hcommon.2.2.2.1, hcommon.2.2.2.2.1,
      hcommon.2.2.2.2.2.1, hcommon.2.2.2.2.2.2.1, hcommon.2.2.2.2.2.2.2, fun va' d hd => ?_⟩
    rcases hleaf va' d hd with h | ⟨hv, -⟩ | h | h
    · exact Or.inl h
    · simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hold
      exact absurd hold hv
    · exact Or.inr (Or.inr (Or.inl (by rw [hdr4]; exact h)))
    · exact Or.inr (Or.inr (Or.inr (by rw [hrl4]; exact h)))

/-! The range clear. -/

theorem va_lt {va : Word} (h : va >>> VA_BITS = 0) : va.toNat < 2 ^ 48 := by
  have h1 : (va >>> VA_BITS).toNat = 0 := by rw [h]; rfl
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h1
  refine Decidable.byContradiction fun hge => ?_
  have h2 : 1 ≤ va.toNat / 2 ^ VA_BITS :=
    (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr
      (by rw [Nat.one_mul]; simp only [VA_BITS]; omega)
  omega

theorem index_pn (va : Word) (l : Nat) :
    (Lane.index va l).toNat = va.toNat / 4096 / 2 ^ (9 * l) % 512 := by
  rw [index_toNat, Nat.div_div_eq_div_mul, Nat.pow_add]

/-- One step down a page-number prefix: the child at entry `i` of a table whose page numbers start
at `vpn` (a multiple of `P * 512`) starts at `vpn + i * P`, and an address in that table whose
index there is `i` lies under it. -/
theorem prefix_step (A vpn i P : Nat) (hP : 0 < P) (hv : vpn % (P * 512) = 0)
    (hA : A / (P * 512) = vpn / (P * 512)) (hi : A / P % 512 = i) :
    A / P = (vpn + i * P) / P := by
  have hq : vpn = P * 512 * (vpn / (P * 512)) := by
    have := Nat.div_add_mod vpn (P * 512)
    omega
  generalize vpn / (P * 512) = q at hq hA
  subst hq
  have h1 : P * 512 * q + i * P = P * (512 * q + i) := by
    rw [Nat.mul_add, Nat.mul_assoc, Nat.mul_comm i P]
  rw [h1, Nat.mul_div_cancel_left _ hP]
  have h2 := Nat.div_add_mod (A / P) 512
  rw [Nat.div_div_eq_div_mul, hA, hi] at h2
  omega

/-- `page` is the table of `level` that the walks of the addresses whose page numbers start at
`vpn` reach, and only theirs. -/
def PrefixPage (s0 : State) (l page vpn : Nat) : Prop :=
  s0.Live page l ∧ vpn % 2 ^ (9 * (l + 1)) = 0 ∧
  ∀ va : Word, va >>> VA_BITS = 0 → s0.tableAt va (ROOT - l) = some page →
    va.toNat / 4096 / 2 ^ (9 * (l + 1)) = vpn / 2 ^ (9 * (l + 1))

theorem Cleared.leaf_n (c : Cleared) (v : Nat) : (c.leaf v).n = c.n + 1 := rfl

theorem Cleared.leaf_pages (c : Cleared) (v : Nat) :
    (c.leaf v).pages =
      if c.pages.size < TLBI_PAGES then c.pages.push (BitVec.ofNat 64 (v <<< 12)) else c.pages :=
  rfl

theorem Cleared.entries_lt {c : Cleared} {l vpn j : Nat} (h : j ∈ c.entries l vpn) :
    j < ENTRIES := by
  simp only [Cleared.entries, List.mem_range'_1, ENTRIES] at h ⊢
  omega

/-- The page of a user address whose page number is `pn`. -/
theorem page_base {va : Word} {pn : Nat} (hva : va >>> VA_BITS = 0) (h : va.toNat / 4096 = pn) :
    va &&& ~~~(Lane.PAGE - 1) = BitVec.ofNat 64 (pn <<< 12) := by
  have hb : va &&& ~~~(Lane.PAGE - 1) = (va >>> 12) <<< 12 := by
    simp only [Lane.PAGE]
    bv_decide
  rw [hb]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 12 = 4096 from rfl, h]

/-- What `clear_in` keeps while it runs, against the state `s0` it started from. -/
structure Good (len : Word) (s0 : State) (st : State × Cleared) : Prop where
  core : Core len st.1
  same : PoolOnly s0 st.1
  tables : ∀ p k j, s0.Live p k → 0 < k → st.1.load p j = s0.load p j
  size : st.2.pages.size = min st.2.n TLBI_PAGES
  cover : ∀ va d, s0.leafOf va = some d →
    st.1.leafOf va = some d ∨ va &&& ~~~(Lane.PAGE - 1) ∈ st.2.pages.toList ∨ TLBI_PAGES < st.2.n
  /-- Every word is as it was or 0: `clear_in` stores only zeroes. -/
  zero : ∀ p j, st.1.load p j = s0.load p j ∨ st.1.load p j = 0
  /-- No page at or past `next` is written. -/
  frame : ∀ p, s0.next ≤ p → ∀ j, st.1.load p j = s0.load p j

theorem Good.tableAt {len : Word} {s0 : State} {st : State × Cleared} (hc0 : Core len s0)
    (hg : Good len s0 st) (va : Word) (n : Nat) (hn : n ≤ ROOT) :
    st.1.tableAt va n = s0.tableAt va n :=
  tableAt_eq_of_tables hc0 hg.same.1 hg.same.2.1 hg.tables va n hn

/-- One cleared leaf keeps `Good`. -/
theorem Good.clear {len : Word} {s0 : State} {u : State} {c : Cleared} (hc0 : Core len s0)
    (hg : Good len s0 (u, c)) {page i vpn : Nat} (hpp : PrefixPage s0 0 page vpn)
    (hi : i < ENTRIES) : Good len s0 (u.store page i 0, c.leaf (vpn + i)) := by
  have hcu : Core len u := hg.core
  have hsu : PoolOnly s0 u := hg.same
  have htu : ∀ p k j, s0.Live p k → 0 < k → u.load p j = s0.load p j := hg.tables
  have hs : c.pages.size = min c.n TLBI_PAGES := hg.size
  have htabu : ∀ va' n', n' ≤ ROOT → u.tableAt va' n' = s0.tableAt va' n' :=
    fun va' n' hn => tableAt_eq_of_tables hc0 hsu.1 hsu.2.1 htu va' n' hn
  have hlu : u.Live page 0 := (hsu.live page 0).mpr hpp.1
  have hpl : u.HasLevel page 0 := hlu.hasLevel
  have hpp' : page < u.pages := by
    have := hcu.lists.live_lt hlu
    have := hcu.shape.nextLe
    omega
  have hld := fun q j => State.load_store' hcu.shape q j (0 : Word) hpp' hi
  have hne : ∀ p k, s0.Live p k → 0 < k → p ≠ page := fun p k hp hk e => by
    rw [e] at hp
    have := hc0.lists.unique hp.hasLevel hpp.1.hasLevel
    omega
  have htab : ∀ va' n', n' ≤ ROOT → (u.store page i 0).tableAt va' n' = s0.tableAt va' n' := by
    intro va' n' hn
    rw [← htabu va' n' hn]
    refine tableAt_eq_of_tables (s' := u.store page i 0) hcu rfl rfl (fun p k j hp hk => ?_) va'
      n' hn
    rw [hld, ite_eq_right (fun h => hne p k ((hsu.live p k).mp hp) hk h.1.symm)]
  have hpn : page < s0.next := hc0.lists.live_lt hpp.1
  refine ⟨core_store_leaf hcu hpl hi (Or.inl rfl), hsu.store _ _ _,
    fun p k j hp hk => ?_, ?_, fun va d hd => ?_, fun q j => ?_, fun q hq j => ?_⟩
  rotate_left 3
  · show (u.store page i 0).load q j = _ ∨ (u.store page i 0).load q j = 0
    rw [hld]
    split
    · exact Or.inr rfl
    · exact hg.zero q j
  · show (u.store page i 0).load q j = _
    rw [hld, ite_eq_right (fun h => by have := h.1; omega)]
    exact hg.frame q hq j
  · show (u.store page i 0).load p j = _
    rw [hld, ite_eq_right (fun h => hne p k hp hk h.1.symm)]
    exact htu p k j hp hk
  · show (c.leaf (vpn + i)).pages.size = min (c.leaf (vpn + i)).n TLBI_PAGES
    rw [Cleared.leaf_pages, Cleared.leaf_n]
    split
    · rw [Array.size_push]
      omega
    · omega
  · rcases hg.cover va d hd with h | h | h
    · change u.leafOf va = some d at h
      obtain ⟨hva, p, hp, hd', hv⟩ := State.leafOf_eq_some h
      by_cases hslot : p = page ∧ (Lane.index va 0).toNat = i
      · right
        obtain ⟨hpe, hidx⟩ := hslot
        rw [hpe] at hp
        have hp0 : s0.tableAt va ROOT = some page := by
          rw [← htabu va ROOT (Nat.le_refl _)]
          exact hp
        have hpre := hpp.2.2 va hva hp0
        have h2 := hpp.2.1
        have e1 : (2 : Nat) ^ (9 * (0 + 1)) = 512 := rfl
        rw [e1] at hpre h2
        have h1 := index_pn va 0
        rw [hidx, show (2 : Nat) ^ (9 * 0) = 1 from rfl, Nat.div_one] at h1
        have hpn : va.toNat / 4096 = vpn + i := by
          have := Nat.div_add_mod (va.toNat / 4096) 512
          have := Nat.div_add_mod vpn 512
          omega
        show _ ∈ (c.leaf (vpn + i)).pages.toList ∨ _ < (c.leaf (vpn + i)).n
        rw [Cleared.leaf_pages, Cleared.leaf_n]
        split
        · left
          rw [Array.toList_push, List.mem_append, page_base hva hpn]
          exact Or.inr (List.mem_singleton_self _)
        · right
          omega
      · left
        have hne' : (u.store page i 0).load p (Lane.index va 0).toNat =
            u.load p (Lane.index va 0).toNat := by
          rw [hld, ite_eq_right (fun e => hslot ⟨e.1.symm, e.2.symm⟩)]
        have hp' : (u.store page i 0).tableAt va ROOT = some p := by
          rw [htab va ROOT (Nat.le_refl _), ← htabu va ROOT (Nat.le_refl _)]
          exact hp
        show (u.store page i 0).leafOf va = some d
        rw [State.leafOf_of hva hp' (by rw [hne', hd']; exact hv), hne', hd']
    · right
      left
      show _ ∈ (c.leaf (vpn + i)).pages.toList
      rw [Cleared.leaf_pages]
      split
      · rw [Array.toList_push, List.mem_append]
        exact Or.inl h
      · exact h
    · right
      right
      show _ < (c.leaf (vpn + i)).n
      rw [Cleared.leaf_n]
      exact Nat.lt_succ_of_lt h

/-- The child a table of a page-number prefix links is the table of the longer prefix. -/
theorem PrefixPage.child {len : Word} {s0 : State} (hc0 : Core len s0) {l page vpn i ch : Nat}
    (hpp : PrefixPage s0 (l + 1) page vpn) (hl : l + 1 ≤ ROOT) (hi512 : i < ENTRIES)
    (hch : s0.child (s0.load page i) = some ch) :
    PrefixPage s0 l ch (vpn + (i <<< (9 * (l + 1)))) := by
  have hlp0 : s0.Live page (l + 1) := hpp.1
  have hchu := (hc0.link hlp0 (Nat.succ_pos l) hi512 hch).2.1
  have hP : 0 < 2 ^ (9 * (l + 1)) := Nat.two_pow_pos _
  have e9 : 9 * (l + 1 + 1) = 9 * (l + 1) + 9 := by omega
  have h2 := hpp.2.1
  rw [e9, Nat.pow_add, show (2 : Nat) ^ 9 = 512 from rfl] at h2
  refine ⟨Or.inr hchu, ?_, ?_⟩
  · have hvP : vpn % 2 ^ (9 * (l + 1)) = 0 := by
      have := Nat.mod_mod_of_dvd vpn (Nat.dvd_mul_right (2 ^ (9 * (l + 1))) 512)
      rw [h2, Nat.zero_mod] at this
      exact this.symm
    rw [Nat.shiftLeft_eq, Nat.add_mul_mod_self_right, hvP]
  · intro va hva hva'
    have e : ROOT - l = ROOT - (l + 1) + 1 := by omega
    rw [e, State.tableAt_succ] at hva'
    obtain ⟨q, hq, hqch⟩ := bind_some_iff.mp hva'
    have hlq := State.tableAt_live' hc0 va (by omega) hq
    rw [show ROOT - (ROOT - (l + 1)) = l + 1 by omega] at hlq hqch
    obtain ⟨hqp, hidx⟩ := hc0.linkedOnce q _ page _ _ _ ch hlq.1 hlq.2 hlp0
      (Nat.succ_pos l) (index_lt _ _) hi512 hqch hch
    rw [hqp] at hq
    have hpre := hpp.2.2 va hva hq
    rw [e9, Nat.pow_add, show (2 : Nat) ^ 9 = 512 from rfl] at hpre
    have hix := index_pn va (l + 1)
    rw [hidx] at hix
    rw [Nat.shiftLeft_eq]
    exact prefix_step _ vpn i _ hP h2 hpre hix.symm

theorem clearIn_good {len : Word} {s0 : State} (hc0 : Core len s0) :
    ∀ (l page vpn : Nat) (st : State × Cleared), l ≤ ROOT → PrefixPage s0 l page vpn →
      Good len s0 st → Good len s0 (clearIn l page vpn st) := by
  intro l
  induction l with
  | zero =>
    intro page vpn st _ hpp hg
    obtain ⟨s, c⟩ := st
    simp only [clearIn]
    apply foldl_inv (Good len s0)
    · exact hg
    · rintro ⟨u, c'⟩ i hi hg'
      have hi512 := Cleared.entries_lt hi
      dsimp only
      split
      · exact hg'
      · exact hg'.clear hc0 hpp hi512
  | succ l ih =>
    intro page vpn st hl hpp hg
    obtain ⟨s, c⟩ := st
    simp only [clearIn]
    apply foldl_inv (Good len s0)
    · exact hg
    · rintro ⟨u, c'⟩ i hi hg'
      have hi512 := Cleared.entries_lt hi
      dsimp only
      split
      · exact hg'
      · split
        · rename_i ch hch
          have hlp0 : s0.Live page (l + 1) := hpp.1
          have hd0 : u.load page i = s0.load page i := hg'.tables page _ i hlp0 (Nat.succ_pos l)
          rw [hd0, State.child_congr hg'.same.1 hg'.same.2.1] at hch
          exact ih ch _ (u, c') (by omega) (hpp.child hc0 hl hi512 hch) hg'
        · exact hg'

/-- `clear_range` does nothing, or runs `clear_in` from the root with an empty `Cleared`. -/
theorem clearRange_cases (b e : Word) (s : State) :
    clearRange b e s = (s, .none) ∨
    ∃ c0 : Cleared, c0.pages = #[] ∧ c0.n = 0 ∧
      clearRange b e s = ((clearIn ROOT 0 0 (s, c0)).1,
        if (clearIn ROOT 0 0 (s, c0)).2.n == 0 then .none
        else if (clearIn ROOT 0 0 (s, c0)).2.n > TLBI_PAGES then .asid
        else .pages (clearIn ROOT 0 0 (s, c0)).2.pages.toList) := by
  unfold clearRange
  split
  · exact Or.inl rfl
  · refine Or.inr ⟨_, ?_, ?_, rfl⟩ <;> rfl

/-- Everything about one range clear: the invariant, the pool words outside leaves, and the leaves
it removes, which the operation it returns covers. -/
theorem clearRange_spec {len : Word} {s s' : State} {op : TlbOp} (b e : Word)
    (hinv : Inv len s) (hc : clearRange b e s = (s', op)) :
    Inv len s' ∧ PoolOnly s s' ∧ Frame s s' ∧ (∀ p j, s'.load p j = s.load p j ∨ s'.load p j = 0) ∧
    (∀ va' n, n ≤ ROOT → s'.tableAt va' n = s.tableAt va' n) ∧
    ∀ va' d, s.leafOf va' = some d → s'.leafOf va' = some d ∨
      (∃ ps, op = .pages ps ∧ va' &&& ~~~(Lane.PAGE - 1) ∈ ps) ∨ op = .asid := by
  have hc0 := hinv.core
  rcases clearRange_cases b e s with h0 | ⟨c0, hp0, hn0, h1⟩
  · rw [h0] at hc
    simp only [Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    exact ⟨hinv, PoolOnly.refl s, Frame.refl s, fun _ _ => Or.inl rfl, fun _ _ _ => rfl,
      fun _ _ h => Or.inl h⟩
  have hpp0 : PrefixPage s ROOT 0 0 := by
    refine ⟨Or.inl ⟨rfl, rfl⟩, Nat.zero_mod _, fun va hva _ => ?_⟩
    rw [Nat.zero_div, Nat.div_div_eq_div_mul,
      show 4096 * 2 ^ (9 * (ROOT + 1)) = 2 ^ 48 from rfl]
    exact Nat.div_eq_of_lt (va_lt hva)
  have hg := clearIn_good hc0 ROOT 0 0 (s, c0) (Nat.le_refl _) hpp0
    ⟨hc0, PoolOnly.refl s, fun _ _ _ _ _ => rfl, by simp [hp0, hn0], fun _ _ h => Or.inl h,
      fun _ _ => Or.inl rfl, fun _ _ _ => rfl⟩
  rw [h1] at hc
  generalize clearIn ROOT 0 0 (s, c0) = r at hg hc
  obtain ⟨st1, c⟩ := r
  simp only [Prod.mk.injEq] at hc
  obtain ⟨hst, hop⟩ := hc
  rw [← hst]
  have hgc : Core len st1 := hg.core
  have hgs : PoolOnly s st1 := hg.same
  have hgt : ∀ p k j, s.Live p k → 0 < k → st1.load p j = s.load p j := hg.tables
  have hs : c.pages.size = min c.n TLBI_PAGES := hg.size
  have hcov : ∀ va d, s.leafOf va = some d → st1.leafOf va = some d ∨
      va &&& ~~~(Lane.PAGE - 1) ∈ c.pages.toList ∨ TLBI_PAGES < c.n := hg.cover
  refine ⟨hgc.inv (hgs.firstPath hinv.1.firstPath), hgs,
    fun p hp j => hg.frame p (by rw [← hgs.2.2.1]; exact hp) j, hg.zero,
    fun va' n hn => tableAt_eq_of_tables hc0 hgs.1 hgs.2.1 hgt va' n hn, fun va' d hd => ?_⟩
  have hcases : 0 < c.n → TLBI_PAGES < c.n ∨ op = .pages c.pages.toList := by
    intro hn
    have h0 : ¬ (c.n == 0) = true := by simp only [beq_iff_eq]; omega
    rw [← hop, ite_eq_right h0]
    by_cases h1 : c.n > TLBI_PAGES
    · exact Or.inl h1
    · rw [ite_eq_right h1]
      exact Or.inr rfl
  have hasid : TLBI_PAGES < c.n → op = .asid := by
    intro hn
    have h0 : ¬ (c.n == 0) = true := by simp only [beq_iff_eq]; omega
    rw [← hop, ite_eq_right h0, ite_eq_left hn]
  rcases hcov va' d hd with h | h | h
  · exact Or.inl h
  · have hlen := List.length_pos_of_mem h
    rw [Array.length_toList] at hlen
    rcases hcases (by omega) with hn | hn
    · exact Or.inr (Or.inr (hasid hn))
    · exact Or.inr (Or.inl ⟨_, hn, h⟩)
  · exact Or.inr (Or.inr (hasid h))

/-! A new shadow. -/

/-- A pool with an empty root and no page with a level keeps the invariant. -/
theorem inv_of_empty {len : Word} {s : State} (hsh : s.Shape) (hn : s.next = 1)
    (hfr : ∀ k, s.fr k = #[]) (hus : ∀ k, s.us k = #[]) (hz : ∀ j, s.load 0 j = 0) :
    Inv len s := by
  have hlev : ∀ p k, s.HasLevel p k → p = 0 ∧ k = ROOT := by
    rintro p k (h | h | h)
    · exact h
    · rw [hfr k] at h
      simp at h
    · rw [hus k] at h
      simp at h
  have hl : s.Lists := ⟨hsh, fun p => by
    rw [cnt_listed, hfr 0, hfr 1, hfr 2, hus 0, hus 1, hus 2, hn]
    simp only [Array.count_empty]
    rw [ite_eq_right (by omega)]⟩
  have hc : Core len s := by
    refine ⟨hl, ?_, ?_, ?_⟩
    · intro q k j c hq hk hj hch
      obtain ⟨rfl, rfl⟩ := hlev q k hq.hasLevel
      rw [hz, State.child_zero] at hch
      cases hch
    · intro q k q' k' j j' c hq hk hq' hk' hj hj' h1 h2
      obtain ⟨rfl, rfl⟩ := hlev q k hq.hasLevel
      rw [hz, State.child_zero] at h1
      cases h1
    · intro q k hq j hj
      obtain ⟨rfl, rfl⟩ := hlev q k hq
      rw [hz]
      exact Or.inl rfl
  exact hc.inv ⟨Or.inl hn, fun p hp _ hpn => absurd hpn (by omega)⟩

theorem new_lists (pages : Nat) (poolIpa : Word) (pool : Array (Array Word)) :
    (∀ k, ({ Shadow.new pages poolIpa with pool } : State).fr k = #[]) ∧
    (∀ k, ({ Shadow.new pages poolIpa with pool } : State).us k = #[]) := by
  constructor <;> intro k <;>
    simp only [State.fr, State.us, Shadow.new, Array.getElem?_replicate] <;> split <;> rfl

end Wall.Shadow

namespace Wall

open Shadow

/-! The invariant holds for a new shadow and every operation keeps it. -/

/-- A new shadow keeps the invariant, over a pool a CPU reset left behind as over a zeroed one:
`Shadow::new` zeroes the root only, and the pages with no level may hold anything. -/
theorem inv_new (len poolIpa : Word) (pages : Nat) (old : Array (Array Word))
    (hpages : ROOT < pages) (hsize : old.size = pages) (hpage : ∀ q ∈ old, q.size = ENTRIES)
    (hipa : poolIpa &&& 0xfff = 0) (hend : poolIpa.toNat + pages * 4096 ≤ 2 ^ 48) :
    Shadow.Inv len ({ Shadow.new pages poolIpa with pool := old }.zero 0) ∧
      Shadow.Inv len (Shadow.new pages poolIpa) := by
  have hrows : ∀ (pool : Array (Array Word)), pool.size = pages →
      (∀ q ∈ pool, q.size = ENTRIES) → ({ Shadow.new pages poolIpa with pool } : State).Shape :=
    fun pool hs hq => ⟨hpages, hs, fun p hp => hq _ (Array.getElem_mem hp), hipa, hend,
      by simp [Shadow.new, LEVELS], by simp [Shadow.new, LEVELS], Nat.one_pos,
      by simp only [ROOT] at hpages; show 1 ≤ pages; omega⟩
  obtain ⟨hfr, hus⟩ := new_lists pages poolIpa old
  refine ⟨inv_of_empty (State.zero_shape (hrows old hsize hpage) 0) rfl hfr hus
    fun j => by rw [State.load_zero, ite_eq_left rfl], ?_⟩
  obtain ⟨hfr', hus'⟩ := new_lists pages poolIpa (Shadow.new pages poolIpa).pool
  have hq : ∀ q ∈ (Shadow.new pages poolIpa).pool, q.size = ENTRIES := by
    intro q hq
    simp only [Shadow.new, Array.mem_replicate] at hq
    rw [hq.2, Array.size_replicate]
  refine inv_of_empty (hrows _ (Array.size_replicate ..) hq) rfl hfr' hus' fun j => ?_
  show ((Array.replicate pages (Array.replicate ENTRIES 0))[0]?.bind (·[j]?)).getD 0 = 0
  rw [Array.getElem?_replicate, ite_eq_left (by simp only [ROOT] at hpages; omega),
    Option.bind_some,
    Array.getElem?_replicate]
  split <;> rfl

/-- A new shadow of four pages over a pool whose words hold old descriptors. -/
example : Shadow.Inv 0x10000
    ({ Shadow.new 4 0x4000_0000 with pool := Array.replicate 4 (Array.replicate 512 3) }.zero 0) :=
  (inv_new 0x10000 0x4000_0000 4 (Array.replicate 4 (Array.replicate 512 3)) (by decide)
    (Array.size_replicate ..)
    (fun q hq => by rw [(Array.mem_replicate.mp hq).2, Array.size_replicate]; rfl)
    (by decide) (by decide)).1

/-- A new shadow of four pages over a pool at 1 GiB, for the examples. -/
theorem inv_new_four : Shadow.Inv 0x10000 (Shadow.new 4 0x4000_0000) :=
  (inv_new 0x10000 0x4000_0000 4 (Array.replicate 4 (Array.replicate 512 0)) (by decide)
    (Array.size_replicate ..)
    (fun q hq => by rw [(Array.mem_replicate.mp hq).2, Array.size_replicate]; rfl)
    (by decide) (by decide)).2

/-- A fill keeps the invariant, and every page keeps its level unless the fill re-levelled the
pool (a flush of the VM pending) and the page lies at or past the new `next` with its words as
they were. -/
theorem inv_fill {len : Word} {s s' : State} {r : Fill} (mem : Word → Option Word)
    (pgd va : Word) (a : Access) (hinv : Shadow.Inv len s)
    (hf : Shadow.fill mem len pgd va a s = (s', r)) :
    Shadow.Inv len s' ∧ Shadow.Kept s s' := by
  have h := fill_spec mem pgd va a hinv hf
  exact ⟨h.1, h.2.1⟩

example : Shadow.Inv 0x10000
    (Shadow.fill (fun _ => none) 0x10000 0 0x1000 .read (Shadow.new 4 0x4000_0000)).1 :=
  (inv_fill (fun _ => none) 0 0x1000 .read inv_new_four (Prod.eta _).symm).1

/-- A range clear keeps the invariant, every page's level and `next`, and writes no page at or
past `next`, so pages that lost their level at a re-level keep their words across it. -/
theorem inv_clearRange {len : Word} {s s' : State} {op : TlbOp} (b e : Word)
    (hinv : Shadow.Inv len s) (hc : Shadow.clearRange b e s = (s', op)) :
    Shadow.Inv len s' ∧ (∀ p level, s'.HasLevel p level ↔ s.HasLevel p level) ∧
      s'.next = s.next ∧ Shadow.Frame s s' := by
  have h := clearRange_spec b e hinv hc
  exact ⟨h.1, fun p level => h.2.1.hasLevel p level, h.2.1.2.2.1, h.2.2.1⟩

example : Shadow.Inv 0x10000 (Shadow.clearRange 0 0x2000 (Shadow.new 4 0x4000_0000)).1 :=
  (inv_clearRange 0 0x2000 inv_new_four (Prod.eta _).symm).1

/-- A clear of the whole tree keeps the invariant, every page's level and `next`, and writes no
page at or past `next` (it zeroes only the root), so pages that lost their level at a re-level
keep their words across it. -/
theorem inv_clearAll {len : Word} {s s' : State} {op : TlbOp} (hinv : Shadow.Inv len s)
    (hc : Shadow.clearAll s = (s', op)) :
    Shadow.Inv len s' ∧ (∀ p level, s'.HasLevel p level ↔ s.HasLevel p level) ∧
      s'.next = s.next ∧ Shadow.Frame s s' := by
  have hs' : s' = (clearAll s).1 := by rw [hc]
  subst hs'
  obtain ⟨hca, hlev, hnext, hsame, -⟩ := clearAll_spec hinv.core
  have hfp := hinv.1.firstPath
  have hpos := hinv.1.shape.nextPos
  refine ⟨hca.inv ⟨by rw [hnext]; exact hfp.1, fun p hp hp3 hpn => (hlev p _).mpr
    (hfp.2 p hp hp3 (by rw [← hnext]; exact hpn))⟩, hlev, hnext,
    fun p hp i => hsame p i (by omega)⟩

example : Shadow.Inv 0x10000 (Shadow.clearAll (Shadow.new 4 0x4000_0000)).1 :=
  (inv_clearAll inv_new_four (Prod.eta _).symm).1

/-- Taking the pending operation keeps the invariant and every page's level. -/
theorem inv_takePending {len : Word} {s : State} (hinv : Shadow.Inv len s) :
    Shadow.Inv len (Shadow.takePending s).1 ∧
      ∀ p level, (Shadow.takePending s).1.HasLevel p level ↔ s.HasLevel p level :=
  ⟨hinv.flags false false s.batched, fun _ _ => Iff.rfl⟩

example : Shadow.Inv 0x10000 (Shadow.takePending (Shadow.new 4 0x4000_0000)).1 :=
  (inv_takePending inv_new_four).1

/-! What the CPU may read of the pool. -/

/-- A fill keeps the pool's IPA and writes no page at or past its new `next`: after a re-level,
the pages that lost their level keep the words walks cached before it read. -/
theorem fill_frame {len : Word} {s s' : State} {r : Fill} (mem : Word → Option Word)
    (pgd va : Word) (a : Access) (hinv : Shadow.Inv len s)
    (hf : Shadow.fill mem len pgd va a s = (s', r)) :
    s'.poolIpa = s.poolIpa ∧ s'.pages = s.pages ∧
      ∀ p, s'.next ≤ p → ∀ i, s'.load p i = s.load p i := by
  have h := fill_spec mem pgd va a hinv hf
  exact ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.1⟩

example : ∀ i, (Shadow.fill (fun _ => none) 0x10000 0 0x1000 .read
    (Shadow.new 4 0x4000_0000)).1.load 4 i = (Shadow.new 4 0x4000_0000).load 4 i :=
  (fill_frame (fun _ => none) 0 0x1000 .read inv_new_four (Prod.eta _).symm).2.2 4 (by decide)

/-- Read with Arm's rules at its level (Arm level `ROOT - level`), each word of a page with a
level is a table descriptor of a pool page with the next level, or a page descriptor at the last
level with nG set, no Contiguous bit and its page inside the memory of `len` bytes, or invalid.
No word is a block descriptor (Arm ARM (DDI 0487), "Translation table descriptor formats": bits
1:0 = 0b01 at levels 1 and 2), so no walk of the pool gives one. -/
theorem core_hw_words {len : Word} {s : State} (hc : Core len s) {p level : Nat}
    (hp : s.HasLevel p level) {i : Nat} (hi : i < ENTRIES) :
    level ≤ ROOT ∧
    (Hw.isTable (ROOT - level) (s.load p i) = true →
      0 < level ∧ ∃ c, s.HasLevel c (level - 1) ∧ 0 < c ∧ c < s.pages ∧
        (s.load p i &&& Hw.ADDR).toNat = s.poolIpa.toNat + c * 4096) ∧
    (Hw.isLeaf (ROOT - level) (s.load p i) = true →
      level = 0 ∧ Hw.global (s.load p i) = false ∧ s.load p i &&& Hw.CONTIGUOUS = 0 ∧
        (s.load p i &&& Hw.ADDR).setWidth 65 + 4096 ≤ len.setWidth 65) := by
  have hl3 := (hc.lists.level_lt hp).2.1
  refine ⟨hl3, fun ht => ?_, fun hlf => ?_⟩
  · rcases hc.word hp hi with h0 | ⟨hk, c, hcl, hd⟩ | ⟨rfl, -⟩
    · rw [h0] at ht
      simp [Hw.isTable] at ht
    · obtain ⟨hcn, -, h0⟩ := hc.lists.level_lt hcl
      have hc0 : 0 < c := by
        rcases Nat.eq_zero_or_pos c with hz | hz
        · have := h0.mp hz
          simp only [ROOT] at this hl3
          omega
        · exact hz
      have hcp : c < s.pages := by have := hc.shape.nextLe; omega
      obtain ⟨hx, -, hoa, -⟩ := desc_bits hc.shape hcp
      refine ⟨hk, c, hcl, hc0, hcp, ?_⟩
      rw [hd, show Hw.ADDR = Lane.OA from rfl, hoa, hx]
    · simp [Hw.isTable, ROOT] at ht
  · rcases hc.word hp hi with h0 | ⟨hk, c, -, hd⟩ | ⟨hk, e, he⟩
    · rw [h0] at hlf
      simp [Hw.isLeaf] at hlf
    · exfalso
      have hlow : s.load p i &&& 0b11 = 0b11 := by rw [hd]; exact desc_low _ _
      unfold Hw.isLeaf at hlf
      rw [hlow] at hlf
      simp only [ROOT] at hl3 hlf
      rcases (by omega : level = 1 ∨ level = 2 ∨ level = 3) with rfl | rfl | rfl <;>
        revert hlf <;> decide
    · obtain ⟨-, hng, hct, -⟩ := leaf_shape he
      refine ⟨hk, ?_, hct, ?_⟩
      · rw [Hw.global, hng]
        decide
      · rw [show Hw.ADDR = Lane.OA from rfl]
        exact (l1_inside len e _ he).2

/-- `core_hw_words` for a shadow with the whole invariant. -/
theorem inv_hw_words {len : Word} {s : State} (hinv : Shadow.Inv len s) {p level : Nat}
    (hp : s.HasLevel p level) {i : Nat} (hi : i < ENTRIES) :
    level ≤ ROOT ∧
    (Hw.isTable (ROOT - level) (s.load p i) = true →
      0 < level ∧ ∃ c, s.HasLevel c (level - 1) ∧ 0 < c ∧ c < s.pages ∧
        (s.load p i &&& Hw.ADDR).toNat = s.poolIpa.toNat + c * 4096) ∧
    (Hw.isLeaf (ROOT - level) (s.load p i) = true →
      level = 0 ∧ Hw.global (s.load p i) = false ∧ s.load p i &&& Hw.CONTIGUOUS = 0 ∧
        (s.load p i &&& Hw.ADDR).setWidth 65 + 4096 ≤ len.setWidth 65) :=
  core_hw_words hinv.core hp hi

example : ROOT ≤ ROOT :=
  (inv_hw_words inv_new_four (Or.inl ⟨rfl, rfl⟩) (i := 0) (by decide)).1

/-- Walks cached before a fill, a re-level's fill too, keep reading well-formed tables right after
that fill: each page with a level before the fill keeps it, or lost it and lies at or past the new
`next`, where the fill writes nothing. Taking those old levels with the new ones, every word read
at its level is still a table descriptor of a page with the next level inside the pool, or a
non-global page descriptor without the Contiguous bit inside the memory of `len` bytes, or
invalid. -/
theorem fill_old_levels {len : Word} {s s' : State} {r : Fill} (mem : Word → Option Word)
    (pgd va : Word) (a : Access) (hinv : Shadow.Inv len s)
    (hf : Shadow.fill mem len pgd va a s = (s', r)) :
    let M := fun p level => s'.HasLevel p level ∨ (s.HasLevel p level ∧ s'.next ≤ p)
    (∀ p level, s.HasLevel p level → M p level) ∧
    ∀ p level, M p level → ∀ i < ENTRIES,
      (Hw.isTable (ROOT - level) (s'.load p i) = true →
        0 < level ∧ ∃ c, M c (level - 1) ∧ 0 < c ∧ c < s'.pages ∧
          (s'.load p i &&& Hw.ADDR).toNat = s'.poolIpa.toNat + c * 4096) ∧
      (Hw.isLeaf (ROOT - level) (s'.load p i) = true →
        level = 0 ∧ Hw.global (s'.load p i) = false ∧ s'.load p i &&& Hw.CONTIGUOUS = 0 ∧
          (s'.load p i &&& Hw.ADDR).setWidth 65 + 4096 ≤ len.setWidth 65) := by
  intro M
  obtain ⟨hinv', hkept⟩ := inv_fill mem pgd va a hinv hf
  obtain ⟨hipa, hpages, hframe⟩ := fill_frame mem pgd va a hinv hf
  have hM : ∀ p level, s.HasLevel p level → M p level := by
    intro p level hp
    rcases hkept p level hp with h | ⟨-, hn, -⟩
    · exact Or.inl h
    · exact Or.inr ⟨hp, hn⟩
  refine ⟨hM, fun p level hp i hi => ?_⟩
  rcases hp with hp | ⟨hp, hn⟩
  · obtain ⟨-, ht, hlf⟩ := inv_hw_words hinv' hp hi
    refine ⟨fun h => ?_, hlf⟩
    obtain ⟨hk, c, hcl, rest⟩ := ht h
    exact ⟨hk, c, Or.inl hcl, rest⟩
  · obtain ⟨-, ht, hlf⟩ := inv_hw_words hinv hp hi
    rw [hframe p hn i]
    refine ⟨fun h => ?_, hlf⟩
    obtain ⟨hk, c, hcl, hc0, hcp, hadd⟩ := ht h
    exact ⟨hk, c, hM c _ hcl, hc0, by rw [hpages]; exact hcp, by rw [hipa]; exact hadd⟩

example : (Shadow.fill (fun _ => none) 0x10000 0 0x1000 .read
      (Shadow.new 4 0x4000_0000)).1.HasLevel 0 ROOT ∨
    ((Shadow.new 4 0x4000_0000).HasLevel 0 ROOT ∧
      (Shadow.fill (fun _ => none) 0x10000 0 0x1000 .read (Shadow.new 4 0x4000_0000)).1.next ≤ 0) :=
  (fill_old_levels (fun _ => none) 0 0x1000 .read inv_new_four (Prod.eta _).symm).1 0 ROOT
    (Or.inl ⟨rfl, rfl⟩)

/-- Every index the model reads or writes the pool at lies inside it: table pages from `child` and
`alloc` are pool pages other than the root, entry indices lie below `ENTRIES`, and every pool page
has `ENTRIES` words. The Rust code indexes the same pages and entries. -/
theorem pool_access_inside {len : Word} {s : State} (hinv : Shadow.Inv len s) :
    0 < s.pages ∧
    (∀ d c, s.child d = some c → 0 < c ∧ c < s.pages) ∧
    (∀ l s' c, s.alloc l = (s', some c) → 0 < c ∧ c < s.pages) ∧
    (∀ va l, (Lane.index va l).toNat < ENTRIES) ∧
    (∀ i j, i < ENTRIES → j ∈ List.range' (i / BATCH * BATCH) BATCH → j < ENTRIES) ∧
    (∀ (c : Cleared) l vpn j, j ∈ c.entries l vpn → j < ENTRIES) ∧
    (∀ p i, p < s.pages → i < ENTRIES → ∃ row, s.pool[p]? = some row ∧ i < row.size) := by
  have hc := hinv.core
  refine ⟨by have := hc.shape.pages; omega, fun d c h => State.child_lt h, fun l s' c h => ?_,
    index_lt, fun i j hi hj => ?_, fun c l vpn j h => Cleared.entries_lt h, fun p i hp hi => ?_⟩
  · obtain ⟨-, -, -, hc0, hcn, -, -, -, -, -, -, -, -, -, hpages, -⟩ := alloc_spec hc h
    have := (alloc_effect hc.shape h).2.1.nextLe
    exact ⟨hc0, by rw [← hpages]; omega⟩
  · rw [List.mem_range'_1] at hj
    simp only [ENTRIES, BATCH] at hi hj ⊢
    omega
  · have hps : p < s.pool.size := by rw [hc.shape.poolSize]; exact hp
    refine ⟨s.pool[p], Array.getElem?_eq_getElem hps, ?_⟩
    rw [hc.shape.pageSize p hps]
    exact hi

example : ∀ p i, p < 4 → i < 512 → ∃ row, (Shadow.new 4 0x4000_0000).pool[p]? = some row ∧
    i < row.size :=
  (pool_access_inside inv_new_four).2.2.2.2.2.2

end Wall
