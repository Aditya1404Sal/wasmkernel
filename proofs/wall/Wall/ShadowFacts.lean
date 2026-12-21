-- SPDX-License-Identifier: MIT
-- Copyright (C) 2026 unkernel contributors

import Wall.Coverage
import Wall.PoolWalk
import Std.Tactic.BVDecide

/-!
What fills and clears do to the shadow's leaves and tables, and how the CPU's walks of the pool
image follow the shadow's walks: the shadow lemmas the one-CPU system (`Wall/System.lean`) and the
ring-mode model build on.
-/

namespace Wall

/-- `untag va`: `va` with its top byte cleared. With TCR_EL1.TBI0 = 1 (`Fence.tcrOk`) the CPU
ignores the top byte of an address TTBR0 translates, and translates `va` as this address.

Arm ARM (DDI 0487), "Address tagging in AArch64 state". -/
def untag (va : Word) : Word := va &&& 0x00ff_ffff_ffff_ffff

namespace Shadow

/-! Addresses: the shadow's walk indices and the CPU's. -/

/-- The shadow's index of an untagged user address at level `ROOT - n` is the CPU's at Arm level
`n`. -/
theorem index_untag (va : Word) {n : Nat} (hn : n ≤ 3) :
    Lane.index (untag va) (ROOT - n) = Hw.index va n := by
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl | rfl <;>
    simp only [Lane.index, Hw.index, Hw.prefixAt, Hw.page, untag, ROOT] <;> bv_decide

theorem untag_va {va : Word} (h : Hw.inRange va = true) : untag va >>> VA_BITS = 0 := by
  simp only [Hw.inRange, beq_iff_eq] at h
  simp only [untag, VA_BITS]
  revert h
  bv_decide

theorem index_of_prefix {va va' : Word} {n m : Nat} (hn : n ≤ 3) (hm : m ≤ n)
    (h : Hw.prefixAt va' n = Hw.prefixAt va n) : Hw.index va' m = Hw.index va m := by
  have hp : ∀ x : Word, Hw.prefixAt x m = Hw.prefixAt x n >>> (9 * (n - m)) := by
    intro x
    unfold Hw.prefixAt
    rw [← BitVec.shiftRight_add]
    congr 1
    omega
  unfold Hw.index
  rw [hp va', hp va, h]

/-- Taking the pending operation keeps every table of the tree. -/
theorem tableAt_takePending (s : State) (va : Word) :
    ∀ n, (takePending s).1.tableAt va n = s.tableAt va n
  | 0 => rfl
  | n + 1 => by
    rw [State.tableAt_succ, State.tableAt_succ, tableAt_takePending s va n]
    rfl

theorem tableAt_congr (s : State) {x y : Word}
    (h : ∀ l, l ≤ ROOT → Lane.index x l = Lane.index y l) :
    ∀ n, n ≤ ROOT → s.tableAt x n = s.tableAt y n
  | 0, _ => rfl
  | n + 1, hn => by
    rw [State.tableAt_succ, State.tableAt_succ, tableAt_congr s h n (by omega),
      h (ROOT - n) (by omega)]

theorem leafOf_congr (s : State) {x y : Word} (h48 : x >>> VA_BITS = y >>> VA_BITS)
    (h : ∀ l, l ≤ ROOT → Lane.index x l = Lane.index y l) : s.leafOf x = s.leafOf y := by
  unfold State.leafOf
  rw [h48, tableAt_congr s h ROOT (Nat.le_refl _), h 0 (Nat.zero_le _)]

/-- Two user addresses in one page reach the same shadow leaf. -/
theorem leafOf_page (s : State) {va va' : Word} (h : Hw.page va' = Hw.page va)
    (hr : Hw.inRange va = true) (hr' : Hw.inRange va' = true) :
    s.leafOf (untag va') = s.leafOf (untag va) := by
  refine leafOf_congr s (by rw [untag_va hr, untag_va hr']) fun l hl => ?_
  simp only [Hw.page] at h
  rcases (by simp only [ROOT] at hl; omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with
    rfl | rfl | rfl | rfl <;> simp only [Lane.index, untag] <;> revert h <;> bv_decide

/-- Two user addresses that agree above Arm level `n + 1` reach the same table there. -/
theorem tableAt_prefix (s : State) {va va' : Word} {n : Nat} (hn : n ≤ 3)
    (h : Hw.prefixAt va' n = Hw.prefixAt va n) :
    s.tableAt (untag va') (n + 1) = s.tableAt (untag va) (n + 1) := by
  have key : ∀ j, j ≤ n + 1 → s.tableAt (untag va') j = s.tableAt (untag va) j := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      rw [State.tableAt_succ, State.tableAt_succ, ih (by omega),
        index_untag va' (by omega : j ≤ 3), index_untag va (by omega : j ≤ 3),
        index_of_prefix (m := j) hn (by omega) h]
  exact key (n + 1) (Nat.le_refl _)

/-! Walks of the CPU along the shadow's paths. -/

theorem tableAt_none_mono {s : State} {va : Word} {n : Nat} (h : s.tableAt va n = none) :
    ∀ m, n ≤ m → s.tableAt va m = none := by
  intro m hm
  induction m with
  | zero =>
    have e : n = 0 := by omega
    subst e
    exact h
  | succ m ih =>
    rcases Nat.lt_or_ge n (m + 1) with hlt | hge
    · rw [State.tableAt_succ, ih (by omega)]
      rfl
    · have e : n = m + 1 := by omega
      subst e
      exact h

theorem live_lt_pages {len : Word} {s : State} (hc : Core len s) {p k : Nat} (h : s.Live p k) :
    p < s.pages := by
  have := hc.lists.live_lt h
  have := hc.shape.nextLe
  omega

theorem level_lt_pages {len : Word} {s : State} (hc : Core len s) {p k : Nat}
    (h : s.HasLevel p k) : p < s.pages := by
  have := (hc.lists.level_lt h).1
  have := hc.shape.nextLe
  omega

theorem isTable_spec {k : Nat} {d : Word} (h : Hw.isTable k d = true) :
    k < 3 ∧ d &&& 0b11 = 0b11 := by
  simpa [Hw.isTable] using h

theorem isLeaf_three {d : Word} (h : Hw.isLeaf 3 d = true) : d &&& 0b11 = 0b11 := by
  simpa [Hw.isLeaf] using h

/-- A word with the table type bits whose output address is pool page `c`'s links `c`. -/
theorem child_of_addr {s : State} (hsh : s.Shape) {d : Word} {c : Nat}
    (hty : d &&& 0b11 = 0b11) (hadd : (d &&& Hw.ADDR).toNat = s.poolIpa.toNat + c * 4096)
    (hc0 : 0 < c) (hcp : c < s.pages) : s.child d = some c := by
  have hoa : d &&& Lane.OA = d &&& Hw.ADDR := rfl
  have hty' : d &&& Lane.TYPE = Lane.TYPE := hty
  unfold State.child
  rw [hty']
  have hge : ¬ (d &&& Lane.OA < s.poolIpa) := by
    rw [BitVec.lt_def, hoa, hadd]
    omega
  have hsub : ((d &&& Lane.OA) - s.poolIpa).toNat / 4096 = c := by
    rw [BitVec.toNat_sub, hoa, hadd]
    have := s.poolIpa.isLt
    have hend := hsh.ipaEnd
    omega
  simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, hge, hsub]
  simp [Nat.pos_iff_ne_zero.mp hc0, hcp]

theorem child_type {s : State} {d : Word} {c : Nat} (h : s.child d = some c) :
    d &&& Lane.TYPE = Lane.TYPE := by
  unfold State.child at h
  split at h
  · cases h
  · rename_i hne
    simpa using hne

/-- A walk of the pool image from the table of the shadow's walk for `va` at Arm level `n` follows
the shadow's walk: it reaches the table of that walk at its own level. -/
theorem walk_follows {len : Word} {s : State} (hinv : Inv len s) {va : Word}
    {n : Nat} {t : Word} {n' : Nat} {t' : Word} (hw : Hw.Walks s.image va n t n' t') :
    ∀ p, n ≤ ROOT → s.tableAt (untag va) n = some p → t.toNat = s.poolIpa.toNat + p * 4096 →
      n' ≤ ROOT ∧ ∃ p', s.tableAt (untag va) n' = some p' ∧
        t'.toNat = s.poolIpa.toNat + p' * 4096 := by
  have hc := hinv.core
  have hsh := hinv.1.shape
  have h3 : ROOT = 3 := rfl
  induction hw with
  | here k t =>
    intro p hk hp ht
    exact ⟨hk, p, hp, ht⟩
  | down k t td k' t' hr htab _ ih =>
    intro p hk hp ht
    have hlive := State.tableAt_live hc (untag va) k p hk hp
    rw [image_read hsh (live_lt_pages hc hlive) ht] at hr
    have hld := Option.some.inj hr
    obtain ⟨hk3, hty⟩ := isTable_spec htab
    have e : ROOT - (ROOT - k) = k := by omega
    obtain ⟨-, hwd, -⟩ := inv_hw_words hinv hlive.hasLevel (hw_index_lt va k)
    obtain ⟨-, c, -, hc0, hcp, hadd⟩ := hwd (by rw [e, hld]; exact htab)
    rw [hld] at hadd
    have hnext : s.tableAt (untag va) (k + 1) = some c := by
      rw [State.tableAt_succ, hp, Option.bind_some, index_untag va (n := k) (by omega), hld]
      exact child_of_addr hsh hty hadd hc0 hcp
    exact ih c (by omega) hnext hadd

/-- A leaf a walk of the pool image reads on the shadow's path for `va` is the shadow's leaf for
`va`: a page descriptor at level 3, not global, without the Contiguous bit. -/
theorem walk_leaf {len : Word} {s : State} (hinv : Inv len s) {va : Word}
    (hva : Hw.inRange va = true) {k : Nat} {t : Word} {p : Nat} (hk : k ≤ ROOT)
    (hp : s.tableAt (untag va) k = some p) (ht : t.toNat = s.poolIpa.toNat + p * 4096) {d : Word}
    (hr : Hw.read s.image va k t = some d) (hl : Hw.isLeaf k d = true) :
    k = 3 ∧ d &&& 0b11 = 0b11 ∧ d &&& Hw.CONTIGUOUS = 0 ∧ Hw.global d = false ∧
      s.leafOf (untag va) = some d := by
  have hc := hinv.core
  have hsh := hinv.1.shape
  have h3 : ROOT = 3 := rfl
  have hlive := State.tableAt_live hc (untag va) k p hk hp
  rw [image_read hsh (live_lt_pages hc hlive) ht] at hr
  have hld := Option.some.inj hr
  have e : ROOT - (ROOT - k) = k := by omega
  obtain ⟨-, -, hwl⟩ := inv_hw_words hinv hlive.hasLevel (hw_index_lt va k)
  obtain ⟨h0, hg, hct, -⟩ := hwl (by rw [e, hld]; exact hl)
  rw [hld] at hg hct
  have hk3 : k = 3 := by omega
  subst hk3
  have hty := isLeaf_three hl
  refine ⟨rfl, hty, hct, hg, ?_⟩
  have hidx : Lane.index (untag va) 0 = Hw.index va 3 := index_untag va (n := 3) (by decide)
  have hv : s.load p (Lane.index (untag va) 0).toNat &&& Lane.VALID ≠ 0 := by
    rw [hidx, hld]
    simp only [Lane.VALID]
    intro h0'
    revert hty h0'
    bv_decide
  rw [State.leafOf_of (untag_va hva) hp hv, hidx, hld]

/-- What the CPU's walker may read: the pool image where the pool is, anything elsewhere. -/
def PoolView (s : State) (pool : Word → Option Word) : Prop :=
  ∀ a w, s.image a = some w → pool a = some w

theorem PoolView.refl (s : State) : PoolView s s.image := fun _ _ h => h

/-- A walk that starts at a pool page with its level reads only the pool: it is a walk of the pool
image. -/
theorem walks_view {len : Word} {s : State} (hinv : Inv len s) {pool : Word → Option Word}
    (hv : PoolView s pool) {va : Word} {k : Nat} {t : Word} {k' : Nat} {t' : Word}
    (hw : Hw.Walks pool va k t k' t') :
    ∀ p, s.HasLevel p (ROOT - k) → k ≤ ROOT → t.toNat = s.poolIpa.toNat + p * 4096 →
      Hw.Walks s.image va k t k' t' := by
  have hc := hinv.core
  have hsh := hinv.1.shape
  have h3 : ROOT = 3 := rfl
  induction hw with
  | here k t => intro _ _ _ _; exact .here k t
  | down k t td k' t' hr htab _ ih =>
    intro p hp hk ht
    have hri := image_read hsh (level_lt_pages hc hp) ht va k
    have hrp : Hw.read pool va k t = some (s.load p (Hw.index va k).toNat) := hv _ _ hri
    rw [hrp] at hr
    have hld := Option.some.inj hr
    obtain ⟨hk3, -⟩ := isTable_spec htab
    have e : ROOT - (ROOT - k) = k := by omega
    obtain ⟨-, hwd, -⟩ := inv_hw_words hinv hp (hw_index_lt va k)
    obtain ⟨-, c, hcl, -, -, hadd⟩ := hwd (by rw [e, hld]; exact htab)
    rw [hld] at hadd
    refine .down k t td k' t' (by rw [hri, hld]) htab (ih c ?_ (by omega) hadd)
    rw [show ROOT - (k + 1) = ROOT - k - 1 by omega]
    exact hcl

/-! The leaves a clear leaves. -/

/-- A tree whose root is empty has no leaf. -/
theorem noLeaf_of_root {s : State} (h : ∀ j, s.load 0 j = 0) (va : Word) : s.leafOf va = none := by
  have h1 : s.tableAt va 1 = none := by
    show s.child (s.load 0 (Lane.index va (ROOT - 0)).toNat) = none
    rw [h, State.child_zero]
  have hR := tableAt_none_mono h1 ROOT (by decide)
  unfold State.leafOf
  rw [hR]
  split <;> rfl

/-- A tree whose only table is the root has no leaf. -/
theorem noLeaf_of_live {len : Word} {s : State} (hc : Core len s)
    (h : ∀ q k, s.Live q k → q = 0 ∧ k = ROOT) (va : Word) : s.leafOf va = none := by
  cases hl : s.leafOf va with
  | none => rfl
  | some d =>
    obtain ⟨-, p, hp, -⟩ := State.leafOf_eq_some hl
    have := (h p _ (State.tableAt_live hc va ROOT p (Nat.le_refl _) hp)).2
    simp [ROOT] at this

/-- A clear of the whole tree leaves no leaf. -/
theorem clearAll_noLeaf {len : Word} {s : State} (hc : Core len s) (va : Word) :
    (clearAll s).1.leafOf va = none := by
  by_cases h : s.used.all (·.isEmpty) = true
  · have he : clearAll s = (s, .none) := by simp [clearAll, h]
    rw [he]
    refine noLeaf_of_live hc (fun q k hq => ?_) va
    rcases hq with hq | hq
    · exact hq
    · exfalso
      unfold State.us at hq
      rw [Array.all_eq_true] at h
      cases hk : s.used[k]? with
      | none =>
        rw [hk] at hq
        simp at hq
      | some arr =>
        rw [hk] at hq
        obtain ⟨hlt, harr⟩ := Array.getElem?_eq_some_iff.mp hk
        have he := h k hlt
        rw [harr] at he
        simp only [Option.getD_some] at hq
        simp only [Array.isEmpty_iff] at he
        rw [he] at hq
        simp at hq
  · refine noLeaf_of_root (fun j => ?_) va
    unfold clearAll
    rw [ite_eq_right h]
    show (s.zero 0).load 0 j = 0
    rw [State.load_zero, ite_eq_left rfl]

/-- A range clear adds no leaf: each leaf after it was there before. -/
theorem clearRange_back {len : Word} {s : State} (hinv : Inv len s) (b e : Word) {va d : Word}
    (h : (clearRange b e s).1.leafOf va = some d) : s.leafOf va = some d := by
  obtain ⟨-, -, -, hzero, htab, -⟩ := clearRange_spec b e hinv (Prod.eta _).symm
  obtain ⟨hva, p, hp, hd, hv⟩ := State.leafOf_eq_some h
  have hsame : (clearRange b e s).1.load p (Lane.index va 0).toNat =
      s.load p (Lane.index va 0).toNat := by
    rcases hzero p (Lane.index va 0).toNat with h1 | h1
    · exact h1
    · rw [h1] at hd
      rw [← hd] at hv
      exact absurd (by decide : (0 : Word) &&& Lane.VALID = 0) hv
  rw [htab va ROOT (Nat.le_refl _)] at hp
  rw [State.leafOf_of hva hp (by rw [← hsame, hd]; exact hv), ← hsame, hd]

/-- One store of 0 changes one word to 0 or nothing. -/
theorem load_store_zero (u : State) (p i q j : Nat) :
    (u.store p i 0).load q j = u.load q j ∨ (u.store p i 0).load q j = 0 := by
  unfold State.load State.store
  by_cases hpq : p = q
  · subst hpq
    rw [Array.getElem?_modify, ite_eq_left rfl]
    cases u.pool[p]? with
    | none => exact Or.inl rfl
    | some row =>
      show ((row.setIfInBounds i 0)[j]?).getD 0 = (row[j]?).getD 0 ∨
        ((row.setIfInBounds i 0)[j]?).getD 0 = 0
      rw [Array.getElem?_setIfInBounds]
      by_cases hij : i = j
      · subst hij
        right
        by_cases hi : i < row.size
        · rw [ite_eq_left rfl, ite_eq_left hi]
          rfl
        · rw [ite_eq_left rfl, ite_eq_right hi]
          rfl
      · left
        rw [ite_eq_right hij]
  · left
    rw [Array.getElem?_modify, ite_eq_right hpq]

/-- `clear_in` keeps the bounds it clears between. -/
theorem clearIn_bounds : ∀ (l page vpn : Nat) (st : State × Cleared),
    (clearIn l page vpn st).2.first = st.2.first ∧ (clearIn l page vpn st).2.last = st.2.last := by
  intro l
  induction l with
  | zero =>
    intro page vpn st
    obtain ⟨s, c⟩ := st
    simp only [clearIn]
    apply foldl_inv (fun t : State × Cleared => t.2.first = c.first ∧ t.2.last = c.last)
    · exact ⟨rfl, rfl⟩
    · rintro ⟨u, c'⟩ i _ h
      have h' : c'.first = c.first ∧ c'.last = c.last := h
      dsimp only
      split
      · exact h'
      · exact h'
  | succ l ih =>
    intro page vpn st
    obtain ⟨s, c⟩ := st
    simp only [clearIn]
    apply foldl_inv (fun t : State × Cleared => t.2.first = c.first ∧ t.2.last = c.last)
    · exact ⟨rfl, rfl⟩
    · rintro ⟨u, c'⟩ i _ h
      have h' : c'.first = c.first ∧ c'.last = c.last := h
      dsimp only
      split
      · exact h'
      · split
        · rename_i ch _
          have := ih ch (vpn + (i <<< (9 * (l + 1)))) (u, c')
          exact ⟨this.1.trans h'.1, this.2.trans h'.2⟩
        · exact h'

/-- `clear_in` stores only zeroes: each word stays or becomes 0. -/
theorem clearIn_zero : ∀ (l page vpn : Nat) (st : State × Cleared) (q j : Nat),
    (clearIn l page vpn st).1.load q j = st.1.load q j ∨
      (clearIn l page vpn st).1.load q j = 0 := by
  intro l
  induction l with
  | zero =>
    intro page vpn st q j
    obtain ⟨s, c⟩ := st
    simp only [clearIn]
    apply foldl_inv (fun t : State × Cleared => t.1.load q j = s.load q j ∨ t.1.load q j = 0)
    · exact Or.inl rfl
    · rintro ⟨u, c'⟩ i _ h
      have h' : u.load q j = s.load q j ∨ u.load q j = 0 := h
      dsimp only
      split
      · exact h'
      · show (u.store page i 0).load q j = s.load q j ∨ (u.store page i 0).load q j = 0
        rcases load_store_zero u page i q j with h2 | h2
        · rw [h2]
          exact h'
        · exact Or.inr h2
  | succ l ih =>
    intro page vpn st q j
    obtain ⟨s, c⟩ := st
    simp only [clearIn]
    apply foldl_inv (fun t : State × Cleared => t.1.load q j = s.load q j ∨ t.1.load q j = 0)
    · exact Or.inl rfl
    · rintro ⟨u, c'⟩ i _ h
      have h' : u.load q j = s.load q j ∨ u.load q j = 0 := h
      dsimp only
      split
      · exact h'
      · split
        · rename_i ch _
          rcases ih ch (vpn + (i <<< (9 * (l + 1)))) (u, c') q j with h2 | h2
          · rw [h2]
            exact h'
          · exact Or.inr h2
        · exact h'

/-- A property that one step of a fold over `xs` makes, at `x`, and the later steps keep. -/
theorem foldl_after {α β : Type} (P Q : β → Prop) (f : β → α → β) (x : α) :
    ∀ (xs : List α) (b : β), x ∈ xs → P b → (∀ b y, y ∈ xs → P b → P (f b y)) →
      (∀ b, P b → Q (f b x)) → (∀ b y, y ∈ xs → P b → Q b → Q (f b y)) → Q (xs.foldl f b)
  | [], _, hx, _, _, _, _ => by cases hx
  | y :: ys, b, hx, hb, hP, hQ, hQs => by
    rw [List.foldl_cons]
    by_cases hy : x ∈ ys
    · exact foldl_after P Q f x ys (f b y) hy (hP b y (List.mem_cons.mpr (Or.inl rfl)) hb)
        (fun b' z hz => hP b' z (List.mem_cons.mpr (Or.inr hz))) hQ
        (fun b' z hz => hQs b' z (List.mem_cons.mpr (Or.inr hz)))
    · have hxy : x = y := by
        rcases List.mem_cons.mp hx with h | h
        · exact h
        · exact absurd h hy
      rw [← hxy]
      have := foldl_inv (fun b => P b ∧ Q b) f ys (f b x)
        ⟨hP b x hx hb, hQ b hb⟩
        (fun b' z hz h => ⟨hP b' z (List.mem_cons.mpr (Or.inr hz)) h.1,
          hQs b' z (List.mem_cons.mpr (Or.inr hz)) h.1 h.2⟩)
      exact this.2

/-- The entry of an address in range under a table of page-number prefix `vpn` is among the
entries `clear_in` visits there. -/
theorem entries_mem (c : Cleared) {l vpn pn : Nat} (hv : vpn % 2 ^ (9 * (l + 1)) = 0)
    (hpre : pn / 2 ^ (9 * (l + 1)) = vpn / 2 ^ (9 * (l + 1)))
    (hF : c.first ≤ pn) (hL : pn ≤ c.last) : pn / 2 ^ (9 * l) % 512 ∈ c.entries l vpn := by
  have e : 2 ^ (9 * (l + 1)) = 2 ^ (9 * l) * 512 := by
    rw [show 9 * (l + 1) = 9 * l + 9 by omega, Nat.pow_add]
  rw [e] at hv hpre
  have hP : 0 < 2 ^ (9 * l) := Nat.two_pow_pos _
  simp only [Cleared.entries, List.mem_range'_1, Nat.shiftRight_eq_div_pow, ENTRIES]
  generalize 2 ^ (9 * l) = P at hP hv hpre ⊢
  have hP5 : 0 < P * 512 := by omega
  obtain ⟨q, hq⟩ : ∃ q, vpn = P * 512 * q :=
    ⟨vpn / (P * 512), (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hv)).symm⟩
  have hq2 : pn / (P * 512) = q := by
    rw [hpre, hq, Nat.mul_div_cancel_left _ hP5]
  have hr := Nat.div_add_mod pn (P * 512)
  rw [hq2] at hr
  have hrlt := Nat.mod_lt pn hP5
  generalize pn % (P * 512) = r at hr hrlt
  have hdiv : pn / P = r / P + 512 * q := by
    rw [← hr, show P * 512 * q + r = r + P * (512 * q) by rw [Nat.mul_assoc, Nat.add_comm],
      Nat.add_mul_div_left _ _ hP]
  have h3 : r / P < 512 := Nat.div_lt_of_lt_mul hrlt
  have hi : pn / P % 512 = r / P := by
    rw [hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h3]
  rw [hi]
  have hvp : vpn ≤ pn := by omega
  have hm : max c.first vpn ≤ pn := Nat.max_le.mpr ⟨hF, hvp⟩
  have h1 : (max c.first vpn - vpn) / P ≤ r / P := Nat.div_le_div_right (by omega)
  have h2 : r / P ≤ (c.last - vpn) / P := Nat.div_le_div_right (by omega)
  omega

theorem tableAt_some_mono {s : State} {va : Word} {n m : Nat} {p : Nat}
    (h : s.tableAt va m = some p) (hnm : n ≤ m) : ∃ q, s.tableAt va n = some q := by
  cases hq : s.tableAt va n with
  | some q => exact ⟨q, rfl⟩
  | none =>
    rw [tableAt_none_mono hq m hnm] at h
    cases h

/-- `clear_in`, from a table on the path of an address in range, leaves that address's leaf
entry invalid. -/
theorem clearIn_gone {len : Word} {s0 : State} (hc0 : Core len s0) (F L : Nat) :
    ∀ (l page vpn : Nat) (st : State × Cleared), l ≤ ROOT → PrefixPage s0 l page vpn →
      Good len s0 st → st.2.first = F → st.2.last = L →
      ∀ va : Word, va >>> VA_BITS = 0 → s0.tableAt va (ROOT - l) = some page →
        F ≤ va.toNat / 4096 → va.toNat / 4096 ≤ L → ∀ p, s0.tableAt va ROOT = some p →
          (clearIn l page vpn st).1.load p (Lane.index va 0).toNat &&& Lane.VALID = 0 := by
  have hinvalid : ∀ (u u' : State) (p j : Nat),
      (u'.load p j = u.load p j ∨ u'.load p j = 0) →
      u.load p j &&& Lane.VALID = 0 → u'.load p j &&& Lane.VALID = 0 := by
    intro u u' p j h hv
    rcases h with h | h
    · rw [h]
      exact hv
    · rw [h]
      decide
  intro l
  induction l with
  | zero =>
    intro page vpn st _ hpp hg hF hL va hva hpage hlo hhi p hp
    have hpe : p = page := by
      have h1 : s0.tableAt va ROOT = some page := hpage
      rw [h1] at hp
      exact (Option.some.inj hp).symm
    subst hpe
    obtain ⟨s, c⟩ := st
    have hF' : c.first = F := hF
    have hL' : c.last = L := hL
    have hmem : (Lane.index va 0).toNat ∈ c.entries 0 vpn := by
      rw [index_pn]
      exact entries_mem c hpp.2.1 (hpp.2.2 va hva hpage) (by rw [hF']; exact hlo)
        (by rw [hL']; exact hhi)
    simp only [clearIn]
    apply foldl_after (fun t : State × Cleared => Good len s0 t ∧ t.2.first = F ∧ t.2.last = L)
      (fun t : State × Cleared => t.1.load p (Lane.index va 0).toNat &&& Lane.VALID = 0) _
      (Lane.index va 0).toNat _ _ hmem ⟨hg, hF, hL⟩
    · rintro ⟨u, c'⟩ j hj ⟨hg', hF2, hL2⟩
      dsimp only
      split
      · exact ⟨hg', hF2, hL2⟩
      · exact ⟨hg'.clear hc0 hpp (Cleared.entries_lt hj), hF2, hL2⟩
    · rintro ⟨u, c'⟩ ⟨hg', -, -⟩
      dsimp only
      split
      · rename_i h0
        simpa using h0
      · have hcu : Core len u := hg'.core
        have hlu : u.Live p 0 := (hg'.same.live p 0).mpr hpp.1
        show (u.store p _ 0).load p _ &&& Lane.VALID = 0
        rw [State.load_store' hcu.shape _ _ 0 (live_lt_pages hcu hlu) (index_lt va 0),
          ite_eq_left ⟨rfl, rfl⟩]
        decide
    · rintro ⟨u, c'⟩ j _ _ hq
      have hq' : u.load p (Lane.index va 0).toNat &&& Lane.VALID = 0 := hq
      dsimp only
      split
      · exact hq'
      · exact hinvalid u _ p _ (load_store_zero u p j p _) hq'
  | succ l ih =>
    intro page vpn st hl hpp hg hF hL va hva hpage hlo hhi p hp
    obtain ⟨s, c⟩ := st
    have hF' : c.first = F := hF
    have hL' : c.last = L := hL
    have hlp0 : s0.Live page (l + 1) := hpp.1
    have e : ROOT - l = ROOT - (l + 1) + 1 := by omega
    obtain ⟨q, hq⟩ := tableAt_some_mono hp (show ROOT - l ≤ ROOT by omega)
    have hchq : s0.child (s0.load page (Lane.index va (l + 1)).toNat) = some q := by
      have hq' := hq
      rw [e, State.tableAt_succ, hpage, Option.bind_some,
        show ROOT - (ROOT - (l + 1)) = l + 1 by omega] at hq'
      exact hq'
    have hmem : (Lane.index va (l + 1)).toNat ∈ c.entries (l + 1) vpn := by
      rw [index_pn]
      exact entries_mem c hpp.2.1 (hpp.2.2 va hva hpage) (by rw [hF']; exact hlo)
        (by rw [hL']; exact hhi)
    simp only [clearIn]
    apply foldl_after (fun t : State × Cleared => Good len s0 t ∧ t.2.first = F ∧ t.2.last = L)
      (fun t : State × Cleared => t.1.load p (Lane.index va 0).toNat &&& Lane.VALID = 0) _
      (Lane.index va (l + 1)).toNat _ _ hmem ⟨hg, hF, hL⟩
    · rintro ⟨u, c'⟩ j hj ⟨hg', hF2, hL2⟩
      dsimp only
      split
      · exact ⟨hg', hF2, hL2⟩
      · split
        · rename_i ch hch
          have hj512 := Cleared.entries_lt hj
          have hd0 : u.load page j = s0.load page j := hg'.tables page _ j hlp0 (Nat.succ_pos l)
          rw [hd0, State.child_congr hg'.same.1 hg'.same.2.1] at hch
          have hb := clearIn_bounds l ch (vpn + (j <<< (9 * (l + 1)))) (u, c')
          exact ⟨clearIn_good hc0 l ch _ (u, c') (by omega) (hpp.child hc0 hl hj512 hch) hg',
            hb.1.trans hF2, hb.2.trans hL2⟩
        · exact ⟨hg', hF2, hL2⟩
    · rintro ⟨u, c'⟩ ⟨hg', hF2, hL2⟩
      dsimp only
      have hd0 : u.load page (Lane.index va (l + 1)).toNat =
          s0.load page (Lane.index va (l + 1)).toNat :=
        hg'.tables page _ _ hlp0 (Nat.succ_pos l)
      have hvalid : ¬ ((u.load page (Lane.index va (l + 1)).toNat &&& Lane.VALID == 0) = true) := by
        rw [hd0]
        intro h0
        have hty := child_type hchq
        simp only [beq_iff_eq] at h0
        revert hty h0
        simp only [Lane.TYPE, Lane.VALID]
        bv_decide
      rw [ite_eq_right hvalid]
      have hch' : u.child (u.load page (Lane.index va (l + 1)).toNat) = some q := by
        rw [hd0, State.child_congr hg'.same.1 hg'.same.2.1]
        exact hchq
      rw [hch']
      exact ih q _ (u, c') (by omega) (hpp.child hc0 hl (index_lt va (l + 1)) hchq) hg' hF2 hL2
        va hva hq hlo hhi p hp
    · rintro ⟨u, c'⟩ j _ _ hqv
      have hqv' : u.load p (Lane.index va 0).toNat &&& Lane.VALID = 0 := hqv
      dsimp only
      split
      · exact hqv'
      · split
        · rename_i ch _
          exact hinvalid u _ p _ (clearIn_zero l ch _ (u, c') p _) hqv'
        · exact hqv'

/-- A range clear removes the leaf of every user address in a page the range touches. -/
theorem clearRange_clears {len : Word} {s : State} (hinv : Inv len s) {b e va : Word}
    (hva : va >>> VA_BITS = 0) (hbe : b < e) (hlo : b >>> 12 ≤ va >>> 12)
    (hhi : va >>> 12 ≤ (e - 1) >>> 12) : (clearRange b e s).1.leafOf va = none := by
  have hc0 := hinv.core
  have hb : b >>> VA_BITS = 0 := by
    simp only [VA_BITS] at hva ⊢
    revert hva hlo
    bv_decide
  have hcond : ¬ (e ≤ b ∨ b >>> VA_BITS ≠ 0) := by
    rintro (h | h)
    · rw [BitVec.le_def] at h
      rw [BitVec.lt_def] at hbe
      omega
    · exact h hb
  let last : Word := if e - 1 ≤ (1 <<< VA_BITS) - 1 then e - 1 else (1 <<< VA_BITS) - 1
  let c0 : Cleared := ⟨(b >>> 12).toNat, (last >>> 12).toNat, #[], 0⟩
  have hrun : (clearRange b e s).1 = (clearIn ROOT 0 0 (s, c0)).1 := by
    unfold clearRange
    split
    · rename_i h
      exact absurd h hcond
    · rfl
  obtain ⟨-, -, -, -, htab, -⟩ := clearRange_spec b e hinv (Prod.eta _).symm
  have hpn : ∀ x : Word, (x >>> 12).toNat = x.toNat / 4096 := fun x => by
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.reducePow]
  have hlo' : c0.first ≤ va.toNat / 4096 := by
    show (b >>> 12).toNat ≤ _
    rw [← hpn va]
    exact BitVec.le_def.mp hlo
  have hhi2 : va >>> 12 ≤ last >>> 12 := by
    show va >>> 12 ≤ (if e - 1 ≤ (1 <<< VA_BITS) - 1 then e - 1 else (1 <<< VA_BITS) - 1) >>> 12
    split
    · exact hhi
    · simp only [VA_BITS] at hva ⊢
      revert hva
      bv_decide
  have hhi' : va.toNat / 4096 ≤ c0.last := by
    show _ ≤ (last >>> 12).toNat
    rw [← hpn va]
    exact BitVec.le_def.mp hhi2
  have hpp0 : PrefixPage s ROOT 0 0 := by
    refine ⟨Or.inl ⟨rfl, rfl⟩, Nat.zero_mod _, fun va hva _ => ?_⟩
    rw [Nat.zero_div, Nat.div_div_eq_div_mul,
      show 4096 * 2 ^ (9 * (ROOT + 1)) = 2 ^ 48 from rfl]
    exact Nat.div_eq_of_lt (va_lt hva)
  have hgone := clearIn_gone hc0 c0.first c0.last ROOT 0 0 (s, c0) (Nat.le_refl _) hpp0
    ⟨hc0, PoolOnly.refl s, fun _ _ _ _ _ => rfl, (Nat.zero_min _).symm, fun _ _ h => Or.inl h,
      fun _ _ => Or.inl rfl, fun _ _ _ => rfl⟩ rfl rfl va hva rfl hlo' hhi'
  cases hp : s.tableAt va ROOT with
  | none =>
    unfold State.leafOf
    rw [htab va ROOT (Nat.le_refl _), hp]
    split <;> rfl
  | some p =>
    have h1 := hgone p hp
    rw [← hrun] at h1
    exact State.leafOf_none (by rw [htab va ROOT (Nat.le_refl _)]; exact hp) h1

/-! The leaves a fill leaves: only the kernel's. -/

/-- `s'` has no leaf `s` does not. -/
def NoNew (s s' : State) : Prop := ∀ va d, s'.leafOf va = some d → s.leafOf va = some d

theorem NoNew.refl (s : State) : NoNew s s := fun _ _ h => h

theorem NoNew.trans {a b c : State} (h₁ : NoNew a b) (h₂ : NoNew b c) : NoNew a c :=
  fun va d h => h₁ va d (h₂ va d h)

/-- One step of the descent adds no leaf: the page it takes is not in the tree, and it links an
empty table. -/
theorem descend_step_noNew {len : Word} {va : Word} {l : Nat} {s : State} {page : Nat}
    (hl : l + 1 ≤ ROOT) (hc : Core len s) (hp : s.tableAt va (ROOT - (l + 1)) = some page)
    {s1 : State} {c : Nat} (ha : s.alloc l = (s1, some c)) :
    NoNew s (s1.store page (Lane.index va (l + 1)).toNat (Fence.poolTableDesc s1.poolIpa c)) := by
  obtain ⟨hc1, -, -, hc0, hcn, -, hcnot, -, hzero, hsame, -, hlive, -, hipa, hpages, -⟩ :=
    alloc_spec hc ha
  have hi := index_lt va (l + 1)
  have hlp : s.Live page (l + 1) := by
    have := State.tableAt_live hc va _ page (by omega) hp
    rwa [show ROOT - (ROOT - (l + 1)) = l + 1 by omega] at this
  have hlp1 : s1.Live page (l + 1) := hlive page _ hlp
  have hnotlive : ∀ q k, s.Live q k → q ≠ c := fun q k hq e => by
    rcases hq with ⟨h0, -⟩ | hu
    · omega
    · exact hcnot k (e ▸ hu)
  have hpc : page ≠ c := hnotlive page _ hlp
  have hpp : page < s1.pages := live_lt_pages hc1 hlp1
  have hcp : c < s1.pages := by have := hc1.shape.nextLe; omega
  have hld := fun q j =>
    State.load_store' hc1.shape (p := page) (i := (Lane.index va (l + 1)).toNat) q j
      (Fence.poolTableDesc s1.poolIpa c) hpp hi
  have htab1 : ∀ va' n, n ≤ ROOT → s1.tableAt va' n = s.tableAt va' n :=
    fun va' => tableAt_eq_of_tables hc hipa hpages
      (fun q k j hq _ => hsame q j (hnotlive q k hq)) va'
  -- The walks of the new state: those of `s1`, or into the new, empty table.
  have hpath : ∀ va' n q, n ≤ ROOT →
      (s1.store page (Lane.index va (l + 1)).toNat
        (Fence.poolTableDesc s1.poolIpa c)).tableAt va' n = some q →
      (q = c ∧ n = ROOT - l) ∨ s1.tableAt va' n = some q := by
    intro va' n
    induction n with
    | zero => intro q _ h; exact Or.inr h
    | succ n ih =>
      intro q hn h
      rw [State.tableAt_succ] at h
      obtain ⟨r, hr, hrq⟩ := bind_some_iff.mp h
      rcases ih r (by omega) hr with ⟨rfl, -⟩ | hr1
      · exfalso
        rw [hld, ite_eq_right (fun e => hpc e.1), hzero, State.child_zero] at hrq
        cases hrq
      · have hlr := State.tableAt_live hc1 va' n r (by omega) hr1
        by_cases hslot : page = r ∧ (Lane.index va (l + 1)).toNat =
            (Lane.index va' (ROOT - n)).toNat
        · obtain ⟨rfl, hidx⟩ := hslot
          left
          have hlev := hc1.lists.unique hlr.hasLevel hlp1.hasLevel
          rw [hld, ite_eq_left ⟨rfl, hidx⟩] at hrq
          have hch : (s1.store page (Lane.index va (l + 1)).toNat
              (Fence.poolTableDesc s1.poolIpa c)).child (Fence.poolTableDesc s1.poolIpa c) =
              some c :=
            (State.child_congr (s := s1) rfl rfl _).trans (State.child_desc hc1.shape hc0 hcp)
          rw [hch] at hrq
          exact ⟨(Option.some.inj hrq).symm, by omega⟩
        · right
          rw [State.tableAt_succ, hr1, Option.bind_some]
          rw [hld, ite_eq_right hslot] at hrq
          exact hrq
  intro va' d h
  obtain ⟨hva', p', hp', hd, hv⟩ := State.leafOf_eq_some h
  rcases hpath va' ROOT p' (Nat.le_refl _) hp' with ⟨rfl, -⟩ | hp1
  · exfalso
    rw [hld, ite_eq_right (fun e => hpc e.1), hzero] at hd
    rw [← hd] at hv
    exact hv (by decide)
  · have hl0 := State.tableAt_live hc1 va' ROOT p' (Nat.le_refl _) hp1
    have hpp' : page ≠ p' := fun e => by
      rw [← e] at hl0
      have := hc1.lists.unique hl0.hasLevel hlp1.hasLevel
      simp [ROOT] at this
    have hs1 : s1.load p' (Lane.index va' 0).toNat = d := by
      rw [← hd, hld, ite_eq_right (fun e => hpp' e.1)]
    rw [htab1 va' ROOT (Nat.le_refl _)] at hp1
    have hls := State.tableAt_live hc va' ROOT p' (Nat.le_refl _) hp1
    have hs : s.load p' (Lane.index va' 0).toNat = d := by
      rw [← hsame _ _ (hnotlive p' _ hls)]
      exact hs1
    rw [State.leafOf_of hva' hp1 (by rw [hs]; exact hv), hs]

/-- The descent adds no leaf. -/
theorem descend_noNew {len : Word} (va : Word) :
    ∀ (l : Nat) (s : State) (page : Nat), l ≤ ROOT → Core len s →
      s.tableAt va (ROOT - l) = some page → NoNew s (leafTable.descend va s l page).1 := by
  intro l
  induction l with
  | zero => intro s page _ _ _; exact NoNew.refl s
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
    | some c => exact ih s c (by omega) hc (htab c hch)
    | none =>
      cases ha : s.alloc l with
      | mk s1 r1 =>
        cases r1 with
        | none =>
          show NoNew s s1
          rw [(State.alloc_none ha).1]
          exact NoNew.refl s
        | some c =>
          obtain ⟨hc2, -, -, -, -, -, -, -, -, -, htab2, -⟩ := descend_step hl hc hp hch ha
          exact (descend_step_noNew hl hc hp ha).trans (ih _ c (by omega) hc2 htab2)

/-- Finding the leaf table adds no leaf. -/
theorem leafTable_noNew {len : Word} {s : State} (va : Word) (hinv : Inv len s) :
    NoNew s (leafTable s va).1 := by
  obtain ⟨m, hm, hmc⟩ := leafTable_mid s va
  have hcm := (mid_spec hinv hmc).1
  have hsm : NoNew s m := by
    rcases hmc with rfl | rfl | ⟨x, -, rfl⟩
    · exact NoNew.refl _
    · intro va' d h
      have e : ({ (clearAll s).1 with dropped := true } : State).leafOf va' =
          (clearAll s).1.leafOf va' := rfl
      rw [e, clearAll_noLeaf hinv.core] at h
      cases h
    · intro va' d h
      have hz : ∀ j, x.relevel.load 0 j = 0 := fun j => by
        show (x.zero 0).load 0 j = 0
        rw [State.load_zero, ite_eq_left rfl]
      rw [noLeaf_of_root hz va'] at h
      cases h
  rw [hm]
  exact hsm.trans (descend_noNew va ROOT m 0 (Nat.le_refl _) hcm rfl)

/-! A fill always gets its leaf table. -/

/-- How many of the levels below `n` have no free page. -/
def emptyBelow (s : State) (n : Nat) : Nat :=
  ((List.range n).filter fun k => (s.fr k).isEmpty).length

theorem emptyBelow_succ (s : State) (n : Nat) :
    emptyBelow s (n + 1) = emptyBelow s n + (if (s.fr n).isEmpty then 1 else 0) := by
  unfold emptyBelow
  rw [show List.range (n + 1) = List.range n ++ [n] from List.range_succ, List.filter_append,
    List.length_append]
  congr 1
  cases hb : (s.fr n).isEmpty <;> simp [hb]

theorem emptyBelow_le (s : State) (n : Nat) : emptyBelow s n ≤ n := by
  unfold emptyBelow
  have := List.length_filter_le (fun k => (s.fr k).isEmpty) (List.range n)
  rw [List.length_range] at this
  exact this

theorem emptyBelow_congr {s s' : State} {n : Nat} (h : ∀ k, k < n → s'.fr k = s.fr k) :
    emptyBelow s' n = emptyBelow s n := by
  unfold emptyBelow
  congr 1
  apply List.filter_congr
  intro k hk
  rw [h k (List.mem_range.mp hk)]

/-- `fits`' count is `emptyBelow`. -/
theorem fits_count (s : State) : ∀ n, n ≤ s.free.size →
    ((s.free.toList.take n).filter (·.isEmpty)).length = emptyBelow s n
  | 0, _ => by simp [emptyBelow]
  | n + 1, hn => by
    rw [List.take_add_one, List.filter_append, List.length_append, fits_count s n (by omega),
      emptyBelow_succ, Array.getElem?_toList]
    congr 1
    have hfr : s.free[n]? = some (s.fr n) := by
      unfold State.fr
      rw [Array.getElem?_eq_getElem (xs := s.free) (i := n) (by omega)]
      rfl
    rw [hfr]
    cases hb : (s.fr n).isEmpty <;> simp [hb]

theorem missing_le (s : State) (va : Word) : ∀ l page, State.missing.go s va l page ≤ l := by
  intro l
  induction l with
  | zero => intro _; exact Nat.le_refl _
  | succ l ih =>
    intro page
    simp only [State.missing.go]
    split
    · exact Nat.le_trans (ih _) (Nat.le_succ l)
    · exact Nat.le_refl _

/-- The descent gets its leaf table when the levels it must allocate have room. -/
theorem descend_some {len : Word} (va : Word) :
    ∀ (l : Nat) (s : State) (page : Nat), l ≤ ROOT → Core len s →
      s.tableAt va (ROOT - l) = some page →
      emptyBelow s (State.missing.go s va l page) ≤ s.pages - s.next →
      ∃ p, (leafTable.descend va s l page).2 = some p := by
  intro l
  induction l with
  | zero => intro s page _ _ _ _; exact ⟨page, rfl⟩
  | succ l ih =>
    intro s page hl hc hp hcnt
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
      have hmiss : State.missing.go s va (l + 1) page = State.missing.go s va l c := by
        simp only [State.missing.go, hch]
      rw [hmiss] at hcnt
      exact ih s c (by omega) hc (htab c hch) hcnt
    | none =>
      have hmiss : State.missing.go s va (l + 1) page = l + 1 := by
        simp only [State.missing.go, hch]
      rw [hmiss, emptyBelow_succ] at hcnt
      cases ha : s.alloc l with
      | mk s1 r1 =>
        cases r1 with
        | none =>
          exfalso
          rcases (State.alloc_none ha).2 with h | ⟨hfe, h⟩
          · have := hc.shape.freeSize
            simp only [LEVELS, ROOT] at this hl
            omega
          · rw [hfe] at hcnt
            simp at hcnt
            omega
        | some c =>
          obtain ⟨hc2, -, -, -, -, -, -, -, -, -, htab2, -, hz2, -⟩ :=
            descend_step hl hc hp hch ha
          refine ih _ c (by omega) hc2 htab2 ?_
          have hmiss2 : State.missing.go (s1.store page (Lane.index va (l + 1)).toNat
              (Fence.poolTableDesc s1.poolIpa c)) va l c = l := by
            rcases l with _ | l'
            · rfl
            · simp only [State.missing.go, hz2, State.child_zero]
          rw [hmiss2]
          show emptyBelow s1 l ≤ s1.pages - s1.next
          obtain ⟨-, -, -, -, -, hpg, -, -, -, hcase⟩ := alloc_effect hc.shape ha
          rcases hcase with ⟨ys, -, hfr, hn⟩ | ⟨hfe, -, -, hfr, hn⟩
          · rw [emptyBelow_congr (s := s) (s' := s1) (n := l)
                (fun k hk => by rw [hfr k, ite_eq_right (by omega)]), hpg, hn]
            omega
          · rw [emptyBelow_congr (s := s) (s' := s1) (n := l) (fun k _ => hfr k), hpg, hn]
            rw [hfe] at hcnt
            simp at hcnt
            omega

/-- The state `leaf_table` descends from, with why it fits. -/
theorem leafTable_fits (s : State) (va : Word) :
    ∃ m, leafTable s va = leafTable.descend va m ROOT 0 ∧
      ((m = s ∧ s.fits (s.missing va) = true) ∨
       (m = { (clearAll s).1 with dropped := true } ∧ m.fits (m.missing va) = true) ∨
       ∃ x, (x = s ∨ x = { (clearAll s).1 with dropped := true }) ∧ m = x.relevel) := by
  unfold leafTable
  by_cases h1 : s.fits (s.missing va) = true
  · exact ⟨s, by simp only [h1, ite_true], Or.inl ⟨rfl, h1⟩⟩
  · by_cases h2 : s.free.all (·.isEmpty) = true
    · by_cases h3 : ({ (clearAll s).1 with dropped := true } : State).fits
          (({ (clearAll s).1 with dropped := true } : State).missing va) = true
      · exact ⟨_, by simp only [h1, h2, h3, ite_true, ite_false, Bool.false_eq_true],
          Or.inr (Or.inl ⟨rfl, h3⟩)⟩
      · exact ⟨_, by simp only [h1, h2, h3, ite_true, ite_false, Bool.false_eq_true],
          Or.inr (Or.inr ⟨_, Or.inr rfl, rfl⟩)⟩
    · exact ⟨_, by simp only [h1, h2, ite_false, Bool.false_eq_true],
        Or.inr (Or.inr ⟨s, Or.inl rfl, rfl⟩)⟩

/-- A fill with more pages than levels (`ROOT < pages`, which `Shadow::new` asserts) always gets
its leaf table, a re-levelling fill too. -/
theorem leafTable_some {len : Word} {s : State} (va : Word) (hinv : Inv len s) :
    ∃ p, (leafTable s va).2 = some p := by
  obtain ⟨m, hm, hmc⟩ := leafTable_fits s va
  rw [hm]
  have hmc' : m = s ∨ m = { (clearAll s).1 with dropped := true } ∨
      ∃ x, (x = s ∨ x = { (clearAll s).1 with dropped := true }) ∧ m = x.relevel := by
    rcases hmc with ⟨h, -⟩ | ⟨h, -⟩ | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hcm := (mid_spec hinv hmc').1
  have hfits : ∀ t : State, t.Shape → t.fits (t.missing va) = true →
      emptyBelow t (State.missing.go t va ROOT 0) ≤ t.pages - t.next := by
    intro t hsh h
    simp only [State.fits, decide_eq_true_eq] at h
    rw [← fits_count t _ (by rw [hsh.freeSize]; exact missing_le t va ROOT 0)]
    exact h
  refine descend_some va ROOT m 0 (Nat.le_refl _) hcm rfl ?_
  rcases hmc with ⟨rfl, h⟩ | ⟨-, h⟩ | ⟨x, -, rfl⟩
  · exact hfits _ hcm.shape h
  · exact hfits _ hcm.shape h
  · have hn : x.relevel.next = 1 := rfl
    have hpg := hcm.shape.pages
    have h1 := emptyBelow_le x.relevel (State.missing.go x.relevel va ROOT 0)
    have h2 := missing_le x.relevel va ROOT 0
    have h3 : ROOT = 3 := rfl
    rw [hn]
    omega

/-- A fill that fails changes nothing: the only refusals are the kernel's and the access's, which
come before the shadow changes, since the leaf table is always found (`leafTable_some`). -/
theorem fill_fault_keeps {len : Word} {s s' : State} (mem : Word → Option Word) (pgd va : Word)
    (a : Access) {a' : Access} (hinv : Inv len s) (hf : fill mem len pgd va a s = (s', .fault a')) :
    s' = s := by
  unfold fill at hf
  cases hle : Lane.leafEntry mem pgd va with
  | none =>
    rw [hle] at hf
    exact (Prod.mk.inj hf).1.symm
  | some te =>
  obtain ⟨table, e⟩ := te
  rw [hle] at hf
  dsimp only at hf
  cases hwant : (Lane.leafAttr (Lane.kernelLeaf len e)).filter
    (fun _ => (Lane.kernelLeaf len e).allows a) with
  | none =>
    rw [hwant] at hf
    exact (Prod.mk.inj hf).1.symm
  | some want =>
  rw [hwant] at hf
  obtain ⟨pg, hpg⟩ := leafTable_some va hinv
  cases hlt : leafTable s va with
  | mk s1 r1 =>
  rw [hlt] at hf hpg
  dsimp only at hpg
  subst hpg
  simp only [] at hf
  generalize fillGroup mem len table pg (Lane.index va 0).toNat
    (s1.store pg (Lane.index va 0).toNat want) = g at hf
  obtain ⟨s3, n⟩ := g
  simp only at hf
  split at hf
  · obtain ⟨-, h⟩ := Prod.mk.inj hf
    cases h
  · obtain ⟨-, h⟩ := Prod.mk.inj hf
    cases h

/-- What `fill_group` writes into an entry: nothing, or the leaf `leaf_attr` builds from the
kernel's PTE at that entry of the kernel's leaf table. -/
theorem fillGroup_words {len : Word} (mem : Word → Option Word) (table : Word) {s : State}
    {page i : Nat} (hsh : s.Shape) (hpp : page < s.pages) (hi : i < ENTRIES) (j0 : Nat) :
    (fillGroup mem len table page i s).1.Shape ∧
    (fillGroup mem len table page i s).1.pages = s.pages ∧
    ((fillGroup mem len table page i s).1.load page j0 = s.load page j0 ∨
      ∃ e', (Lane.checkedAdd table (BitVec.ofNat 64 (j0 * 8))).bind (Lane.load mem) = some e' ∧
        Lane.leafAttr (Lane.kernelLeaf len e') =
          some ((fillGroup mem len table page i s).1.load page j0)) := by
  unfold fillGroup
  apply foldl_inv (fun t : State × Nat => t.1.Shape ∧ t.1.pages = s.pages ∧
    (t.1.load page j0 = s.load page j0 ∨
      ∃ e', (Lane.checkedAdd table (BitVec.ofNat 64 (j0 * 8))).bind (Lane.load mem) = some e' ∧
        Lane.leafAttr (Lane.kernelLeaf len e') = some (t.1.load page j0)))
  · exact ⟨hsh, rfl, Or.inl rfl⟩
  · rintro ⟨u, n⟩ j hj h
    obtain ⟨hshu, hpu, hw⟩ : u.Shape ∧ u.pages = s.pages ∧ (u.load page j0 = s.load page j0 ∨
        ∃ e', (Lane.checkedAdd table (BitVec.ofNat 64 (j0 * 8))).bind (Lane.load mem) = some e' ∧
          Lane.leafAttr (Lane.kernelLeaf len e') = some (u.load page j0)) := h
    have hj512 : j < ENTRIES := by
      rw [List.mem_range'_1] at hj
      simp only [ENTRIES, BATCH] at hi hj ⊢
      omega
    have hpp' : page < u.pages := by rw [hpu]; exact hpp
    simp only []
    split
    · exact ⟨hshu, hpu, hw⟩
    · split
      · exact ⟨hshu, hpu, hw⟩
      · rename_i e he
        split
        · rename_i d _ hd
          have hld := State.load_store' hshu page j0 d hpp' hj512
          refine ⟨State.store_shape hshu _ _ _, hpu, ?_⟩
          show (u.store page j d).load page j0 = s.load page j0 ∨
            ∃ e', _ ∧
              Lane.leafAttr (Lane.kernelLeaf len e') = some ((u.store page j d).load page j0)
          rw [hld]
          split
          · rename_i hpj
            obtain ⟨-, rfl⟩ := hpj
            exact Or.inr ⟨e, he, hd⟩
          · exact hw
        · exact ⟨hshu, hpu, hw⟩

/-- The lane's walk for an address that shares the upper three indices with one whose walk found
`(table, e)` reads the same leaf table, at its own index. -/
theorem leafEntryFrom_nb (mem : Word → Option Word) {va va' : Word} :
    ∀ (l : Nat) (t table e : Word), Lane.leafEntryFrom mem va l t = some (table, e) →
      (∀ m, 0 < m → m ≤ l → Lane.index va' m = Lane.index va m) →
      Lane.leafEntryFrom mem va' l t =
        (Lane.checkedAdd table (Lane.index va' 0 * 8)).bind fun x =>
          (Lane.load mem x).bind fun e' => some (table, e')
  | 0, t, table, e, h, _ => by
    have h0 : Lane.leafEntryFrom mem va 0 t = (Lane.checkedAdd t (Lane.index va 0 * 8)).bind
        fun x => (Lane.load mem x).bind fun e => some (t, e) := rfl
    rw [h0] at h
    obtain ⟨x, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e', -, h⟩ := Option.bind_eq_some_iff.mp h
    have ht : t = table := congrArg Prod.fst (Option.some.inj h)
    subst ht
    rfl
  | l + 1, t, table, e, h, hidx => by
    have hs : ∀ v, Lane.leafEntryFrom mem v (l + 1) t =
        (Lane.checkedAdd t (Lane.index v (l + 1) * 8)).bind fun x =>
          (Lane.load mem x).bind fun e =>
            if (e &&& Lane.Pte.V == 0 ||
                e &&& (Lane.Pte.R ||| Lane.Pte.W ||| Lane.Pte.X) != 0) = true
            then none
            else Lane.leafEntryFrom mem v l (Lane.ptePa e) := fun _ => rfl
    rw [hs] at h
    rw [hs, hidx (l + 1) (Nat.succ_pos l) (Nat.le_refl _)]
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e', he, h⟩ := Option.bind_eq_some_iff.mp h
    rw [hx, Option.bind_some, he, Option.bind_some]
    split at h
    · cases h
    · rename_i hc
      rw [ite_eq_right hc]
      exact leafEntryFrom_nb mem l _ table e h (fun m hm hml => hidx m hm (by omega))

/-- Every leaf after a fill was there before, or comes from a kernel PTE that kwemu's walk of the
memory the fill read ends on, through `leaf_attr`. -/
theorem fill_prov {len : Word} {s s' : State} {r : Fill} (word : Word → Word) (pgd va : Word)
    (a : Access) (hinv : Inv len s) (hf : fill (memOf len word) len pgd va a s = (s', r))
    (va' d : Word) (hd : s'.leafOf va' = some d) :
    s.leafOf va' = some d ∨ ∃ e, Kwemu.walk (memOf len word) pgd va' = .leaf e ∧
      Lane.leafAttr (Lane.kernelLeaf len e) = some d := by
  unfold fill at hf
  cases hle : Lane.leafEntry (memOf len word) pgd va with
  | none =>
    rw [hle] at hf
    rw [← (Prod.mk.inj hf).1] at hd
    exact Or.inl hd
  | some te =>
  obtain ⟨table, e⟩ := te
  rw [hle] at hf
  dsimp only at hf
  cases hwant : (Lane.leafAttr (Lane.kernelLeaf len e)).filter
    (fun _ => (Lane.kernelLeaf len e).allows a) with
  | none =>
    rw [hwant] at hf
    rw [← (Prod.mk.inj hf).1] at hd
    exact Or.inl hd
  | some want =>
  rw [hwant] at hf
  have hwok : Lane.leafAttr (Lane.kernelLeaf len e) = some want :=
    (Option.filter_eq_some_iff.mp hwant).1
  have hnew := leafTable_noNew va hinv
  obtain ⟨hcl, -, -, -, -, -, -, -, -, -, hresl⟩ := leafTable_spec va hinv
  obtain ⟨pg, hpg⟩ := leafTable_some va hinv
  cases hlt : leafTable s va with
  | mk s1 r1 =>
  rw [hlt] at hf hnew hcl hresl hpg
  dsimp only at hnew hcl hresl hpg
  subst hpg
  simp only [] at hf
  have hpt : s1.tableAt va ROOT = some pg := hresl pg rfl
  have hlp : s1.Live pg 0 := State.tableAt_live hcl va ROOT pg (Nat.le_refl _) hpt
  have hp0 : s1.HasLevel pg 0 := hlp.hasLevel
  have hpp : pg < s1.pages := live_lt_pages hcl hlp
  have hi := index_lt va 0
  have hld2 := fun q j =>
    State.load_store' hcl.shape (p := pg) (i := (Lane.index va 0).toNat) q j want hpp hi
  have hc2 := core_store_leaf hcl hp0 hi (Or.inr (Or.inr ⟨rfl, e, hwok⟩))
  obtain ⟨-, hpo3, hq3, hpj3⟩ := fillGroup_spec (len := len) (memOf len word) table hc2
    ((PoolOnly.store (PoolOnly.refl s1) _ _ _).hasLevel pg 0 |>.mpr hp0) hi
  have hgw := fun j => (fillGroup_words (len := len) (memOf len word) table
    (i := (Lane.index va 0).toNat) hc2.shape (show pg < s1.pages from hpp) hi j).2.2
  generalize fillGroup (memOf len word) len table pg (Lane.index va 0).toNat
    (s1.store pg (Lane.index va 0).toNat want) = g at hf hpo3 hq3 hpj3 hgw
  obtain ⟨s3, n⟩ := g
  simp only at hpo3 hq3 hpj3 hf hgw
  have hs' : s' = { s3 with batched := s3.batched + n } := by
    split at hf <;> exact (Prod.mk.inj hf).1.symm
  subst hs'
  have hd3 : s3.leafOf va' = some d := hd
  obtain ⟨hva', p', hp', hdv, hv⟩ := State.leafOf_eq_some hd3
  have hpo : PoolOnly s1 s3 := hpo3
  have hq4 : ∀ q j, q ≠ pg → s3.load q j = s1.load q j := fun q j hq => by
    rw [hq3 q j hq, hld2, ite_eq_right (fun h => hq h.1.symm)]
  have htab3 : ∀ va'' n', n' ≤ ROOT → s3.tableAt va'' n' = s1.tableAt va'' n' :=
    fun va'' => tableAt_eq_of_tables (s' := s3) hcl hpo.1 hpo.2.1 (fun q k j hl hk => hq4 q j
      (fun e => by
        rw [e] at hl
        have := hcl.lists.unique hl.hasLevel hp0
        omega)) va''
  rw [htab3 va' ROOT (Nat.le_refl _)] at hp'
  have hkw : ∀ e', Lane.leafEntry (memOf len word) pgd va' = some (table, e') →
      Lane.leafAttr (Lane.kernelLeaf len e') = some d →
      s.leafOf va' = some d ∨ ∃ e, Kwemu.walk (memOf len word) pgd va' = .leaf e ∧
        Lane.leafAttr (Lane.kernelLeaf len e) = some d := by
    intro e' h1 h2
    refine Or.inr ⟨e', ?_, h2⟩
    rw [(l1_walk_agrees len word pgd va').1 table e' h1, ite_eq_left (leafAttr_valid len e' d h2)]
  by_cases hpe : p' = pg
  · subst hpe
    have hinj := tableAt_inj hcl va' va ROOT p' (Nat.le_refl _) hp' hpt
    have hidx : ∀ m, 0 < m → m ≤ 3 → Lane.index va' m = Lane.index va m := by
      intro m hm0 hm3
      have := hinj (ROOT - m) (by simp only [ROOT]; omega)
      rwa [show ROOT - (ROOT - m) = m by simp only [ROOT]; omega] at this
    have hfrom : Lane.leafEntryFrom (memOf len word) va 3 pgd = some (table, e) := by
      unfold Lane.leafEntry at hle
      split at hle
      · cases hle
      · exact hle
    have hnb := leafEntryFrom_nb (memOf len word) 3 pgd table e hfrom hidx
    have hle' : Lane.leafEntry (memOf len word) pgd va' =
        (Lane.checkedAdd table (Lane.index va' 0 * 8)).bind fun x =>
          (Lane.load (memOf len word) x).bind fun e' => some (table, e') := by
      unfold Lane.leafEntry
      have h48 : ¬ ((va' >>> 48 != 0) = true) := by
        simp only [VA_BITS] at hva'
        simp [hva']
      rw [ite_eq_right h48]
      exact hnb
    by_cases hix : (Lane.index va' 0).toNat = (Lane.index va 0).toNat
    · have hwne : want ≠ 0 := fun h0 => by
        have := (leaf_shape hwok).2.2.2
        rw [h0] at this
        exact absurd this (by decide)
      have hwant3 : s3.load p' (Lane.index va 0).toNat = want := by
        rw [hpj3 _ ?_]
        · rw [hld2, ite_eq_left ⟨rfl, rfl⟩]
        · rw [hld2, ite_eq_left ⟨rfl, rfl⟩]
          exact hwne
      rw [hix, hwant3] at hdv
      subst hdv
      apply hkw e _ hwok
      have hidx0 : Lane.index va' 0 = Lane.index va 0 := BitVec.eq_of_toNat_eq hix
      rw [hle', hidx0]
      have hself := leafEntryFrom_nb (memOf len word) (va' := va) 3 pgd table e hfrom
        (fun _ _ _ => rfl)
      rw [← hself]
      exact hfrom
    · rcases hgw (Lane.index va' 0).toNat with h0 | ⟨e', hrd, hattr⟩
      · left
        have hs1 : s1.load p' (Lane.index va' 0).toNat = d := by
          rw [← hdv, h0, hld2, ite_eq_right (fun h => hix h.2.symm)]
        apply hnew va' d
        rw [State.leafOf_of hva' hp' (by rw [hs1]; exact hv), hs1]
      · rw [hdv] at hattr
        apply hkw e' _ hattr
        rw [hle']
        obtain ⟨x, hx, hlx⟩ := Option.bind_eq_some_iff.mp hrd
        have hmul : Lane.index va' 0 * 8 = BitVec.ofNat 64 ((Lane.index va' 0).toNat * 8) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_mul, BitVec.toNat_ofNat]
          rfl
        rw [hmul, hx, Option.bind_some, hlx, Option.bind_some]
  · left
    have hs1 : s1.load p' (Lane.index va' 0).toNat = d := by
      rw [← hq4 p' _ hpe]
      exact hdv
    apply hnew va' d
    rw [State.leafOf_of hva' hp' (by rw [hs1]; exact hv), hs1]

end Shadow

end Wall
