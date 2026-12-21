-- SPDX-License-Identifier: MIT
-- Copyright (C) 2026 unkernel contributors

import Wall.ShadowFacts
import Std.Tactic.BVDecide

/-!
The host's changes to the shadow pool as the stores they are. `Shadow` in `shadow.rs` writes the
pool one 64-bit word at a time (`store`, a Release store; `zero` is `ENTRIES` stores of 0), and in
ring mode the ring vCPU's walker may read the pool between any two of them. `fillStores`,
`clearRangeStores` and `clearAllStores` list the stores of a fill, a range clear and a clear of the
whole tree in the code's order; applying a list gives the operation's pool (`stores_apply`).
`Op.acts` adds the `dsb ishst` that `Shadow::alloc` runs between a new table page's zeros and the
store that links it. `ring_fill_walks` says what a walk meets at the pool image after every prefix
of the stores.
`would_relevel_exact` and `fill_keeps_levels` tie the ring's re-level stop (`would_relevel`) to
`leafTable`.
-/

namespace Wall.Shadow

/-- One 64-bit store: entry `index` of table page `page` becomes `value`. -/
structure Store where
  page : Nat
  index : Nat
  value : Word
  deriving DecidableEq, Repr

namespace State

/-- The state after `l`'s stores, in order; only the pool changes. -/
def apply (s : State) (l : List Store) : State :=
  l.foldl (fun s st => s.store st.page st.index st.value) s

/-- Two states whose pools read the same: same IPA, same size, same words. -/
def SamePool (u v : State) : Prop :=
  u.poolIpa = v.poolIpa ∧ u.pages = v.pages ∧ ∀ q j, u.load q j = v.load q j

end State

/-- The stores of `zero`: every entry of page `p`, in order, becomes 0. -/
def zeroStores (p : Nat) : List Store := (List.range ENTRIES).map fun i => ⟨p, i, 0⟩

/-! Applying stores. -/

theorem apply_nil (s : State) : s.apply [] = s := rfl

theorem apply_cons (s : State) (st : Store) (l : List Store) :
    s.apply (st :: l) = (s.store st.page st.index st.value).apply l := rfl

theorem apply_append (s : State) (l₁ l₂ : List Store) :
    s.apply (l₁ ++ l₂) = (s.apply l₁).apply l₂ := List.foldl_append ..

theorem apply_poolOnly (s : State) (l : List Store) : PoolOnly s (s.apply l) :=
  foldl_inv (PoolOnly s) _ l s (PoolOnly.refl s) fun _ _ _ h => h.store _ _ _

theorem apply_shape {s : State} (h : s.Shape) (l : List Store) : (s.apply l).Shape :=
  foldl_inv State.Shape _ l s h fun _ _ _ hu => State.store_shape hu _ _ _

/-- A store changes its own word, if it lies in the pool, and no other. -/
theorem load_store_any {s : State} (h : s.Shape) (p i q j : Nat) (v : Word) :
    (s.store p i v).load q j =
      if p = q ∧ i = j ∧ p < s.pages ∧ i < ENTRIES then v else s.load q j := by
  by_cases hin : p < s.pages ∧ i < ENTRIES
  · rw [State.load_store' h q j v hin.1 hin.2]
    by_cases e : p = q ∧ i = j
    · rw [ite_eq_left e, ite_eq_left ⟨e.1, e.2, hin⟩]
    · rw [ite_eq_right e, ite_eq_right fun h' => e ⟨h'.1, h'.2.1⟩]
  · rw [ite_eq_right fun h' => hin ⟨h'.2.2.1, h'.2.2.2⟩]
    unfold State.store State.load
    rw [Array.getElem?_modify]
    by_cases hpq : p = q
    · subst hpq
      rw [ite_eq_left rfl]
      by_cases hp : p < s.pool.size
      · rw [Array.getElem?_eq_getElem hp]
        have hps : p < s.pages := by rw [← h.poolSize]; exact hp
        have hi : ¬ i < s.pool[p].size := by
          rw [h.pageSize p hp]; exact fun hh => hin ⟨hps, hh⟩
        by_cases hij : i = j
        · subst hij
          simp [hi]
        · simp [hij]
      · rw [Array.getElem?_eq_none (by omega)]
        rfl
    · rw [ite_eq_right hpq]

theorem SamePool.refl (u : State) : u.SamePool u := ⟨rfl, rfl, fun _ _ => rfl⟩

theorem SamePool.symm {u v : State} (h : u.SamePool v) : v.SamePool u :=
  ⟨h.1.symm, h.2.1.symm, fun q j => (h.2.2 q j).symm⟩

theorem SamePool.trans {u v w : State} (h₁ : u.SamePool v) (h₂ : v.SamePool w) : u.SamePool w :=
  ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, fun q j => (h₁.2.2 q j).trans (h₂.2.2 q j)⟩

theorem SamePool.image {u v : State} (h : u.SamePool v) : u.image = v.image := by
  funext a
  unfold State.image
  rw [h.1, h.2.1]
  split <;> simp only [h.2.2]

theorem SamePool.store {u v : State} (hu : u.Shape) (hv : v.Shape) (h : u.SamePool v)
    (p i : Nat) (x : Word) : (u.store p i x).SamePool (v.store p i x) :=
  ⟨h.1, h.2.1, fun q j => by rw [load_store_any hu, load_store_any hv, h.2.1, h.2.2]⟩

theorem SamePool.apply {u v : State} (hu : u.Shape) (hv : v.Shape) (h : u.SamePool v) :
    ∀ l, (u.apply l).SamePool (v.apply l)
  | [] => h
  | st :: l =>
    SamePool.apply (State.store_shape hu _ _ _) (State.store_shape hv _ _ _)
      (SamePool.store hu hv h st.page st.index st.value) l

/-- Zero stores to page `p` at the indices `js`. -/
theorem load_apply_zeros {s : State} (h : s.Shape) (p : Nat) :
    ∀ (js : List Nat) (q j : Nat),
      (s.apply (js.map fun i => (⟨p, i, 0⟩ : Store))).load q j =
        if p = q ∧ j ∈ js ∧ p < s.pages ∧ j < ENTRIES then 0 else s.load q j := by
  intro js
  induction js generalizing s with
  | nil => intro q j; simp [apply_nil]
  | cons i js ih =>
    intro q j
    rw [List.map_cons, apply_cons, ih (State.store_shape h _ _ _), load_store_any h]
    show (if p = q ∧ j ∈ js ∧ p < s.pages ∧ j < ENTRIES then 0 else _) = _
    by_cases e1 : p = q ∧ j ∈ js ∧ p < s.pages ∧ j < ENTRIES
    · rw [ite_eq_left e1, ite_eq_left ⟨e1.1, List.mem_cons_of_mem _ e1.2.1, e1.2.2⟩]
    · rw [ite_eq_right e1]
      by_cases e2 : p = q ∧ i = j ∧ p < s.pages ∧ i < ENTRIES
      · rw [ite_eq_left e2,
          ite_eq_left ⟨e2.1, e2.2.1 ▸ List.mem_cons_self .., e2.2.2.1, e2.2.1 ▸ e2.2.2.2⟩]
      · rw [ite_eq_right e2]
        refine (ite_eq_right fun e3 => ?_).symm
        rcases List.mem_cons.mp e3.2.1 with e4 | e4
        · exact e2 ⟨e3.1, e4.symm, e3.2.2.1, e4 ▸ e3.2.2.2⟩
        · exact e1 ⟨e3.1, e4, e3.2.2⟩

/-- `zeroStores p` gives `zero p`'s pool. -/
theorem zeroStores_apply {s : State} (h : s.Shape) (p : Nat) :
    (s.apply (zeroStores p)).SamePool (s.zero p) := by
  refine ⟨(apply_poolOnly s _).1, (apply_poolOnly s _).2.1, fun q j => ?_⟩
  have hz : zeroStores p = (List.range ENTRIES).map fun i => (⟨p, i, 0⟩ : Store) := rfl
  rw [hz, load_apply_zeros h, State.load_zero]
  by_cases e : p = q
  · subst e
    rw [ite_eq_left rfl]
    by_cases e2 : j ∈ List.range ENTRIES ∧ p < s.pages ∧ j < ENTRIES
    · rw [ite_eq_left ⟨rfl, e2⟩]
    · rw [ite_eq_right fun e3 => e2 e3.2]
      refine State.load_of_shape h ?_
      rw [List.mem_range] at e2
      omega
  · rw [ite_eq_right fun e3 => e e3.1, ite_eq_right e]

/-- Stores of words with bit 0 clear leave each word as it was or with bit 0 clear. -/
theorem load_apply_inert {s : State} (h : s.Shape) :
    ∀ {l : List Store}, (∀ st ∈ l, st.value &&& 1 = 0) → ∀ q j,
      (s.apply l).load q j = s.load q j ∨ (s.apply l).load q j &&& 1 = 0 := by
  intro l
  induction l generalizing s with
  | nil => intro _ q j; exact Or.inl rfl
  | cons st l ih =>
    intro hl q j
    rw [apply_cons]
    rcases ih (State.store_shape h _ _ _) (fun x hx => hl x (List.mem_cons_of_mem _ hx)) q j
      with e | e
    · rw [e, load_store_any h]
      split
      · exact Or.inr (hl st List.mem_cons_self)
      · exact Or.inl rfl
    · exact Or.inr e

/-- Stores of zeros leave each word as it was or 0. -/
theorem load_apply_zero {s : State} (h : s.Shape) :
    ∀ {l : List Store}, (∀ st ∈ l, st.value = 0) → ∀ q j,
      (s.apply l).load q j = s.load q j ∨ (s.apply l).load q j = 0 := by
  intro l
  induction l generalizing s with
  | nil => intro _ q j; exact Or.inl rfl
  | cons st l ih =>
    intro hl q j
    rw [apply_cons]
    rcases ih (State.store_shape h _ _ _) (fun x hx => hl x (List.mem_cons_of_mem _ hx)) q j
      with e | e
    · rw [e, load_store_any h]
      split
      · exact Or.inr (hl st List.mem_cons_self)
      · exact Or.inl rfl
    · exact Or.inr e

/-- The stores of `l`, each into a word with bit 0 clear at the time it lands. -/
def Fresh : State → List Store → Prop
  | _, [] => True
  | s, st :: l => s.load st.page st.index &&& 1 = 0 ∧ Fresh (s.store st.page st.index st.value) l

/-- After a prefix of fresh stores, each word is the one after all of them, or has bit 0 clear. -/
theorem fresh_take {s : State} (hs : s.Shape) :
    ∀ {l : List Store}, Fresh s l → ∀ n q j,
      (s.apply (l.take n)).load q j = (s.apply l).load q j ∨
        (s.apply (l.take n)).load q j &&& 1 = 0 := by
  intro l
  induction l generalizing s with
  | nil => intro _ n q j; exact Or.inl (by simp)
  | cons st l ih =>
    intro hf n q j
    have hs' := State.store_shape hs st.page st.index st.value
    cases n with
    | zero =>
      rw [List.take_zero, apply_nil, apply_cons]
      by_cases e : st.page = q ∧ st.index = j
      · obtain ⟨rfl, rfl⟩ := e
        exact Or.inr hf.1
      · have hq : (s.store st.page st.index st.value).load q j = s.load q j := by
          rw [load_store_any hs, ite_eq_right fun e' => e ⟨e'.1, e'.2.1⟩]
        rcases ih hs' hf.2 0 q j with e2 | e2
        · rw [List.take_zero, apply_nil, hq] at e2
          exact Or.inl e2
        · rw [List.take_zero, apply_nil, hq] at e2
          exact Or.inr e2
    | succ n =>
      rw [List.take_succ_cons, apply_cons, apply_cons]
      exact ih hs' hf.2 n q j

/-! What holds at the image after every prefix. -/

/-- `P` holds at the state after every prefix of `l`'s stores from `s`. -/
def Prefixes (P : State → Prop) (s : State) (l : List Store) : Prop :=
  ∀ n, P (s.apply (l.take n))

theorem Prefixes.nil {P : State → Prop} {s : State} (h : P s) : Prefixes P s [] :=
  fun n => by rw [List.take_nil, apply_nil]; exact h

theorem Prefixes.append {P : State → Prop} {s : State} {l₁ l₂ : List Store}
    (h₁ : Prefixes P s l₁) (h₂ : Prefixes P (s.apply l₁) l₂) : Prefixes P s (l₁ ++ l₂) := by
  intro n
  rw [List.take_append, apply_append]
  by_cases hn : n ≤ l₁.length
  · rw [Nat.sub_eq_zero_of_le hn, List.take_zero, apply_nil]
    exact h₁ n
  · rw [List.take_of_length_le (by omega)]
    exact h₂ _

theorem Prefixes.cons {P : State → Prop} {s : State} {st : Store} {l : List Store} (h : P s)
    (h' : Prefixes P (s.store st.page st.index st.value) l) : Prefixes P s (st :: l) := by
  intro n
  cases n with
  | zero => exact h
  | succ n => rw [List.take_succ_cons, apply_cons]; exact h' n

/-- The whole list is one of its prefixes. -/
theorem Prefixes.all {P : State → Prop} {s : State} {l : List Store} (h : Prefixes P s l) :
    P (s.apply l) := by
  have := h l.length
  rwa [List.take_length] at this

/-- Prefixes from two states with the same pool, for a `P` that reads only the pool. -/
theorem Prefixes.same {P : State → Prop}
    (hP : ∀ u v, u.SamePool v → v.Shape → P v → P u) {s t : State} (hs : s.Shape)
    (ht : t.Shape) (h : s.SamePool t) {l : List Store} (hp : Prefixes P t l) : Prefixes P s l :=
  fun n => hP _ _ (SamePool.apply hs ht h _) (apply_shape ht _) (hp n)

/-! Images a walk reads like a shadow state. -/

/-- Each word of a page with a level in `m` reads in `u` as `m`'s word, or with bit 0 clear, an
invalid descriptor at every level, where a walk stops with nothing. -/
def Inert (u m : State) : Prop :=
  u.poolIpa = m.poolIpa ∧ u.pages = m.pages ∧
    ∀ p k, m.HasLevel p k → ∀ i, u.load p i = m.load p i ∨ u.load p i &&& 1 = 0

theorem Inert.refl (m : State) : Inert m m := ⟨rfl, rfl, fun _ _ _ _ => Or.inl rfl⟩

theorem Inert.same {u v m : State} (h : u.SamePool v) (hv : Inert v m) : Inert u m :=
  ⟨h.1.trans hv.1, h.2.1.trans hv.2.1, fun p k hp i => by rw [h.2.2]; exact hv.2.2 p k hp i⟩

/-- An image made from `m` by stores of words with bit 0 clear. -/
theorem inert_of_zeros {m : State} (hm : m.Shape) {l : List Store}
    (hl : ∀ st ∈ l, st.value &&& 1 = 0) : Inert (m.apply l) m :=
  ⟨(apply_poolOnly m l).1, (apply_poolOnly m l).2.1,
    fun _ _ _ i => load_apply_inert hm hl _ i⟩

/-- `u` is `m`'s pool with some words zeroed: every word of `u` is `m`'s word or 0. -/
def Zeroed (u m : State) : Prop :=
  u.poolIpa = m.poolIpa ∧ u.pages = m.pages ∧ ∀ p i, u.load p i = m.load p i ∨ u.load p i = 0

theorem Zeroed.refl (m : State) : Zeroed m m := ⟨rfl, rfl, fun _ _ => Or.inl rfl⟩

theorem Zeroed.trans {a b c : State} (h₁ : Zeroed a b) (h₂ : Zeroed b c) : Zeroed a c := by
  refine ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, fun p i => ?_⟩
  rcases h₁.2.2 p i with e | e
  · rw [e]; exact h₂.2.2 p i
  · exact Or.inr e

theorem SamePool.zeroed {u v : State} (h : u.SamePool v) : Zeroed u v :=
  ⟨h.1, h.2.1, fun p i => Or.inl (h.2.2 p i)⟩

/-- A walk reads a pool with words zeroed as it reads the old one, or stops earlier. -/
theorem Zeroed.inert {u m : State} (h : Zeroed u m) : Inert u m :=
  ⟨h.1, h.2.1, fun p _ _ i => (h.2.2 p i).imp id fun e => by rw [e]; rfl⟩

theorem zeroed_of_zeros {s : State} (h : s.Shape) {l : List Store}
    (hl : ∀ st ∈ l, st.value = 0) : Zeroed (s.apply l) s :=
  ⟨(apply_poolOnly s l).1, (apply_poolOnly s l).2.1, load_apply_zero h hl⟩

theorem zeroStores_zero (p : Nat) : ∀ st ∈ zeroStores p, st.value = 0 := by
  intro st h
  simp only [zeroStores, List.mem_map] at h
  obtain ⟨_, _, rfl⟩ := h
  rfl

theorem zeroStores_bit0 (p : Nat) : ∀ st ∈ zeroStores p, st.value &&& 1 = 0 := fun st h => by
  rw [zeroStores_zero p st h]
  rfl

theorem bit0_of_isTable {k : Nat} {d : Word} (h : Hw.isTable k d = true) : d &&& 1 ≠ 0 := by
  have h3 := (isTable_spec h).2
  intro h0
  bv_decide

theorem bit0_of_isLeaf {k : Nat} {d : Word} (h : Hw.isLeaf k d = true) : d &&& 1 ≠ 0 := by
  have h3 : d &&& 0b11 = 0b11 ∨ d &&& 0b11 = 0b01 := by
    unfold Hw.isLeaf at h
    by_cases e : d &&& 0b11 = 0b11
    · exact Or.inl e
    · simp at h
      rcases h with ⟨-, h⟩ | ⟨-, h⟩
      · exact absurd h e
      · exact Or.inr h
  intro h0
  rcases h3 with h3 | h3 <;> bv_decide

/-- An image inert over `m` is safe to walk wherever `m` is. -/
theorem Inert.walkSafe {len : Word} {u m : State} (h : Inert u m) {L : Nat → Nat → Prop}
    (hL : ∀ p k, L p k → m.HasLevel p k) (hm : WalkSafe len m L) : WalkSafe len u L := by
  intro p level hp
  obtain ⟨hpp, hl, hw⟩ := hm p level hp
  refine ⟨by rw [h.2.1]; exact hpp, hl, fun i hi => ?_⟩
  rcases h.2.2 p level (hL p level hp) i with e | e
  · rw [e, h.1, h.2.1]
    exact hw i hi
  · exact ⟨fun ht => absurd e (bit0_of_isTable ht), fun hlf => absurd e (bit0_of_isLeaf hlf)⟩

/-- A walk of an image inert over `m` from a table of `m`'s walk for `va` reads only valid words,
so it is a walk of `m`'s pool. -/
theorem Inert.walks {len : Word} {u m : State} (h : Inert u m) (hu : u.Shape) (hc : Core len m)
    {va : Word} {k : Nat} {t : Word} {k' : Nat} {t' : Word} (hw : Hw.Walks u.image va k t k' t') :
    ∀ p, k ≤ ROOT → m.tableAt (untag va) k = some p → t.toNat = m.poolIpa.toNat + p * 4096 →
      Hw.Walks m.image va k t k' t' := by
  induction hw with
  | here k t => intro _ _ _ _; exact .here k t
  | down k t td k' t' hr htab _ ih =>
    intro p hk hp ht
    have hlive := State.tableAt_live hc (untag va) k p hk hp
    have hpp := live_lt_pages hc hlive
    have hru := image_read hu (by rw [h.2.1]; exact hpp) (by rw [h.1]; exact ht) va k
    rw [hru] at hr
    have hld := Option.some.inj hr
    have heq : u.load p (Hw.index va k).toNat = m.load p (Hw.index va k).toNat := by
      rcases h.2.2 p _ hlive.hasLevel (Hw.index va k).toNat with e | e
      · exact e
      · exact absurd (hld ▸ e) (bit0_of_isTable htab)
    have hrm : Hw.read m.image va k t = some td := by
      rw [image_read hc.shape hpp ht va k, ← heq, hld]
    obtain ⟨hk1, p', hp', ht'⟩ :=
      walk_follows hc (.down k t td (k + 1) _ hrm htab (.here _ _)) p hk hp ht
    exact .down k t td k' t' hrm htab (ih p' hk1 hp' ht')

/-- What a walk of the image `u` meets during an operation from `s` to `s'`: `u` is inert over a
shadow state `m` with `Core`, whose levels lie between `s`'s and `s'`'s; when `keep`, `m` also
has every table of `s`'s walks and no leaf that is neither `s`'s nor `s'`'s. -/
def Covers (len : Word) (s s' : State) (keep : Prop) (u : State) : Prop :=
  ∃ m, Core len m ∧ Inert u m ∧ (∀ p k, s.HasLevel p k → m.HasLevel p k) ∧
    (∀ p k, m.HasLevel p k → s'.HasLevel p k) ∧
    (keep → (∀ va n p, n ≤ ROOT → s.tableAt va n = some p → m.tableAt va n = some p) ∧
      ∀ va d, m.leafOf va = some d → s.leafOf va = some d ∨ s'.leafOf va = some d)

theorem Covers.same {len : Word} {s s' : State} {keep : Prop} :
    ∀ u v, u.SamePool v → v.Shape → Covers len s s' keep v → Covers len s s' keep u := by
  rintro u v h - ⟨m, hc, hi, rest⟩
  exact ⟨m, hc, hi.same h, rest⟩

/-- (a) of `ring_fill_walks` at one image. -/
theorem Covers.walks {len : Word} {s s' u : State} {keep : Prop} (hu : u.Shape)
    (h : Covers len s s' keep u) (hipa : u.poolIpa = s.poolIpa) {va : Word} {k : Nat} {t : Word}
    {k' : Nat} {t' : Word} {p : Nat} (hp : s.HasLevel p (ROOT - k)) (hk : k ≤ ROOT)
    (ht : t.toNat = s.poolIpa.toNat + p * 4096) (hw : Hw.Walks u.image va k t k' t') :
    ∃ p', s'.HasLevel p' (ROOT - k') ∧ k' ≤ ROOT ∧ t'.toNat = s.poolIpa.toNat + p' * 4096 ∧
      ∀ d, Hw.read u.image va k' t' = some d → Hw.isLeaf k' d = true →
        k' = 3 ∧ Hw.global d = false ∧ d &&& Hw.CONTIGUOUS = 0 ∧
          (d &&& Hw.ADDR).setWidth 65 + 4096 ≤ len.setWidth 65 := by
  obtain ⟨m, hc, hi, hsm, hms, -⟩ := h
  have hws := hi.walkSafe (fun _ _ h => h) hc.walkSafe
  obtain ⟨p', hp', -, -, hk', ht'⟩ :=
    walks_safe hu hws hw p (hsm p _ hp) hk (by rw [hipa]; exact ht)
  refine ⟨p', hms p' _ hp', hk', by rw [← hipa]; exact ht', ?_⟩
  exact (walk_end_safe hu hws hp' hk' ht').2

/-- (b) of `ring_fill_walks` at one image. -/
theorem Covers.leaf {len : Word} {s s' u : State} {keep : Prop} (hu : u.Shape)
    (h : Covers len s s' keep u) (hkeep : keep) (hipa : u.poolIpa = s.poolIpa) {va : Word}
    (hva : Hw.inRange va = true) {k : Nat} {t : Word} {k' : Nat} {t' : Word} {p : Nat}
    (hk : k ≤ ROOT) (hp : s.tableAt (untag va) k = some p)
    (ht : t.toNat = s.poolIpa.toNat + p * 4096) (hw : Hw.Walks u.image va k t k' t') {d : Word}
    (hr : Hw.read u.image va k' t' = some d) (hl : Hw.isLeaf k' d = true) :
    s.leafOf (untag va) = some d ∨ s'.leafOf (untag va) = some d := by
  obtain ⟨m, hc, hi, -, -, hk2⟩ := h
  obtain ⟨htab, hleaf⟩ := hk2 hkeep
  have hpm := htab _ k p hk hp
  have htm : t.toNat = m.poolIpa.toNat + p * 4096 := by rw [← hi.1, hipa]; exact ht
  have hwm := hi.walks hu hc hw p hk hpm htm
  obtain ⟨hk', p', hp', ht'⟩ := walk_follows hc hwm p hk hpm htm
  have hlive := State.tableAt_live hc (untag va) k' p' hk' hp'
  have hpp := live_lt_pages hc hlive
  have hru := image_read hu (by rw [hi.2.1]; exact hpp) (by rw [hi.1]; exact ht') va k'
  rw [hru] at hr
  have hld := Option.some.inj hr
  have heq : u.load p' (Hw.index va k').toNat = m.load p' (Hw.index va k').toNat := by
    rcases hi.2.2 p' _ hlive.hasLevel (Hw.index va k').toNat with e | e
    · exact e
    · exact absurd (hld ▸ e) (bit0_of_isLeaf hl)
  have hrm : Hw.read m.image va k' t' = some d := by
    rw [image_read hc.shape hpp ht' va k', ← heq, hld]
  exact hleaf _ _ (walk_leaf hc hva hk' hp' ht' hrm hl).2.2.2.2

/-- A clear writes no word with bit 0 set: at every prefix, the image is inert over `s`. -/
theorem covers_zeros {len : Word} {s s' : State} {keep : Prop} (hc : Core len s)
    (hlev : ∀ p k, s.HasLevel p k → s'.HasLevel p k) {l : List Store}
    (hl : ∀ st ∈ l, st.value = 0) : Prefixes (Covers len s s' keep) s l :=
  fun n => ⟨s, hc, inert_of_zeros hc.shape fun st h => by rw [hl st (List.mem_of_mem_take h)]; rfl,
    fun _ _ h => h, hlev, fun _ => ⟨fun _ _ _ _ h => h, fun _ _ h => Or.inl h⟩⟩

theorem PoolOnly.trans {a b c : State} (h₁ : PoolOnly a b) (h₂ : PoolOnly b c) : PoolOnly a c :=
  ⟨h₂.1.trans h₁.1, h₂.2.1.trans h₁.2.1, h₂.2.2.1.trans h₁.2.2.1, h₂.2.2.2.1.trans h₁.2.2.2.1,
    h₂.2.2.2.2.1.trans h₁.2.2.2.2.1, h₂.2.2.2.2.2.1.trans h₁.2.2.2.2.2.1,
    h₂.2.2.2.2.2.2.trans h₁.2.2.2.2.2.2⟩

theorem SamePool.zero {u v : State} (h : u.SamePool v) (p : Nat) : (u.zero p).SamePool (v.zero p) :=
  ⟨h.1, h.2.1, fun q j => by rw [State.load_zero, State.load_zero, h.2.2]⟩

/-- Stores to other pages leave page `q` as it was. -/
theorem load_apply_other {s : State} (h : s.Shape) {q : Nat} :
    ∀ {l : List Store}, (∀ st ∈ l, st.page ≠ q) → ∀ j, (s.apply l).load q j = s.load q j := by
  intro l
  induction l generalizing s with
  | nil => intro _ j; rfl
  | cons st l ih =>
    intro hl j
    rw [apply_cons, ih (State.store_shape h _ _ _) (fun x hx => hl x (List.mem_cons_of_mem _ hx)),
      load_store_any h, ite_eq_right fun e => hl st List.mem_cons_self e.1]

/-! Clears of the whole tree. -/

/-- `clear_all`'s stores: the root's `zero`, if any page is used. -/
def clearAllStores (s : State) : List Store :=
  if s.used.all (·.isEmpty) then [] else zeroStores 0

theorem clearAllStores_zero (s : State) : ∀ st ∈ clearAllStores s, st.value = 0 := by
  intro st h
  unfold clearAllStores at h
  split at h
  · cases h
  · simp only [zeroStores, List.mem_map] at h
    obtain ⟨_, _, rfl⟩ := h
    rfl

theorem clearAllStores_apply {s : State} (h : s.Shape) :
    (s.apply (clearAllStores s)).SamePool (clearAll s).1 := by
  unfold clearAllStores clearAll
  by_cases hu : s.used.all (·.isEmpty) = true
  · rw [ite_eq_left hu, ite_eq_left hu]
    exact SamePool.refl s
  · rw [ite_eq_right hu, ite_eq_right hu]
    exact SamePool.trans (zeroStores_apply h 0) ⟨rfl, rfl, fun _ _ => rfl⟩

/-! Range clears. -/

/-- `clearIn`, with the stores it makes logged after the third component. -/
def clearInW : Nat → Nat → Nat → State × Cleared × List Store → State × Cleared × List Store
  | 0, page, vpn, (s, c, w) =>
    (c.entries 0 vpn).foldl (init := (s, c, w)) fun (s, c, w) i =>
      if s.load page i &&& Lane.VALID == 0 then (s, c, w)
      else (s.store page i 0, c.leaf (vpn + i), w ++ [⟨page, i, 0⟩])
  | l + 1, page, vpn, (s, c, w) =>
    (c.entries (l + 1) vpn).foldl (init := (s, c, w)) fun (s, c, w) i =>
      let d := s.load page i
      if d &&& Lane.VALID == 0 then (s, c, w)
      else
        match s.child d with
        | some ch => clearInW l ch (vpn + (i <<< (9 * (l + 1)))) (s, c, w)
        | none => (s, c, w)

theorem clearInW_spec : ∀ (l page vpn : Nat) (s : State) (c : Cleared) (w : List Store),
    ∃ x, clearInW l page vpn (s, c, w) =
        ((clearIn l page vpn (s, c)).1, (clearIn l page vpn (s, c)).2, w ++ x) ∧
      (clearIn l page vpn (s, c)).1 = s.apply x ∧ ∀ st ∈ x, st.value = 0 := by
  intro l
  induction l with
  | zero =>
    intro page vpn s c w
    simp only [clearInW, clearIn]
    generalize c.entries 0 vpn = xs
    induction xs generalizing s c w with
    | nil => exact ⟨[], by simp, rfl, by simp⟩
    | cons i xs ih =>
      simp only [List.foldl_cons]
      by_cases hv : (s.load page i &&& Lane.VALID == 0) = true
      · simp only [hv, ite_true]
        exact ih s c w
      · simp only [hv, Bool.false_eq_true, ite_false]
        obtain ⟨x, h1, h2, h3⟩ := ih (s.store page i 0) (c.leaf (vpn + i)) (w ++ [⟨page, i, 0⟩])
        refine ⟨⟨page, i, 0⟩ :: x, ?_, ?_, ?_⟩
        · rw [h1]
          simp
        · rw [h2]
          rfl
        · intro st hst
          rcases List.mem_cons.mp hst with rfl | h
          · rfl
          · exact h3 st h
  | succ l ihl =>
    intro page vpn s c w
    simp only [clearInW, clearIn]
    generalize c.entries (l + 1) vpn = xs
    induction xs generalizing s c w with
    | nil => exact ⟨[], by simp, rfl, by simp⟩
    | cons i xs ih =>
      simp only [List.foldl_cons]
      by_cases hv : (s.load page i &&& Lane.VALID == 0) = true
      · simp only [hv, ite_true]
        exact ih s c w
      · simp only [hv, Bool.false_eq_true, ite_false]
        cases hch : s.child (s.load page i) with
        | none => exact ih s c w
        | some ch =>
          simp only []
          obtain ⟨x2, e1, e2, e3⟩ := ihl ch (vpn + (i <<< (9 * (l + 1)))) s c w
          rw [e1]
          obtain ⟨x, h1, h2, h3⟩ := ih (clearIn l ch (vpn + (i <<< (9 * (l + 1)))) (s, c)).1
            (clearIn l ch (vpn + (i <<< (9 * (l + 1)))) (s, c)).2 (w ++ x2)
          refine ⟨x2 ++ x, ?_, ?_, ?_⟩
          · rw [h1, List.append_assoc]
          · rw [h2, e2, apply_append]
          · intro st hst
            rcases List.mem_append.mp hst with h | h
            · exact e3 st h
            · exact h3 st h

theorem clearIn_stores (s : State) (c : Cleared) :
    s.apply (clearInW ROOT 0 0 (s, c, [])).2.2 = (clearIn ROOT 0 0 (s, c)).1 ∧
      ∀ st ∈ (clearInW ROOT 0 0 (s, c, [])).2.2, st.value = 0 := by
  obtain ⟨x, h1, h2, h3⟩ := clearInW_spec ROOT 0 0 s c []
  rw [h1]
  simp only [List.nil_append]
  exact ⟨h2.symm, h3⟩

/-- `clear_range`'s stores. -/
def clearRangeStores (b e : Word) (st : State) : List Store :=
  if e ≤ b ∨ b >>> VA_BITS ≠ 0 then []
  else
    let top : Word := (1 <<< VA_BITS) - 1
    let last := if e - 1 ≤ top then e - 1 else top
    (clearInW ROOT 0 0 (st, ⟨(b >>> 12).toNat, (last >>> 12).toNat, #[], 0⟩, [])).2.2

theorem clearRangeStores_spec (b e : Word) (s : State) :
    s.apply (clearRangeStores b e s) = (clearRange b e s).1 ∧
      ∀ st ∈ clearRangeStores b e s, st.value = 0 := by
  unfold clearRangeStores clearRange
  split
  · exact ⟨rfl, by simp⟩
  · dsimp only
    refine ⟨?_, (clearIn_stores s _).2⟩
    rw [(clearIn_stores s _).1]

theorem clearRange_poolOnly (b e : Word) (s : State) : PoolOnly s (clearRange b e s).1 := by
  rw [← (clearRangeStores_spec b e s).1]
  exact apply_poolOnly s _

/-! `fill_group`. -/

/-- The word `fill_group` stores into entry `j` of `page` from state `t`, if any. -/
def groupWord (mem : Word → Option Word) (len table : Word) (page i : Nat) (t : State) (j : Nat) :
    Option Word :=
  if j == i || t.load page j &&& Lane.VALID != 0 then none
  else
    match (Lane.checkedAdd table (BitVec.ofNat 64 (j * 8))).bind (Lane.load mem) with
    | none => none
    | some e =>
      let w := Lane.kernelLeaf len e
      match w, Lane.leafAttr w with
      | .leaf _ true _ false _, some d => some d
      | _, _ => none

/-- `fill_group`'s stores over the entries `js`, from state `t`. -/
def groupStores (mem : Word → Option Word) (len table : Word) (page i : Nat) :
    List Nat → State → List Store
  | [], _ => []
  | j :: js, t =>
    match groupWord mem len table page i t j with
    | some d => ⟨page, j, d⟩ :: groupStores mem len table page i js (t.store page j d)
    | none => groupStores mem len table page i js t

theorem groupStores_page (mem : Word → Option Word) (len table : Word) (page i : Nat) :
    ∀ (js : List Nat) (t : State),
      ∀ st ∈ groupStores mem len table page i js t, st.page = page := by
  intro js
  induction js with
  | nil => intro _ st h; cases h
  | cons j js ih =>
    intro t st h
    simp only [groupStores] at h
    split at h
    · rcases List.mem_cons.mp h with rfl | h
      · rfl
      · exact ih _ st h
    · exact ih _ st h

/-- `fill_group`'s pool is its stores', each into a word with bit 0 clear. -/
theorem fillGroup_stores (mem : Word → Option Word) (len table : Word) (page i : Nat) (s : State) :
    (fillGroup mem len table page i s).1 =
        s.apply (groupStores mem len table page i (List.range' (i / BATCH * BATCH) BATCH) s) ∧
      Fresh s (groupStores mem len table page i (List.range' (i / BATCH * BATCH) BATCH) s) := by
  unfold fillGroup
  generalize List.range' (i / BATCH * BATCH) BATCH = js
  generalize (0 : Nat) = n
  induction js generalizing s n with
  | nil => exact ⟨rfl, trivial⟩
  | cons j js ih =>
    simp only [List.foldl_cons, groupStores, groupWord]
    by_cases hc : (j == i || s.load page j &&& Lane.VALID != 0) = true
    · simp only [hc, ite_true]
      exact ih s n
    · simp only [hc, Bool.false_eq_true, ite_false]
      have hf : s.load page j &&& 1 = 0 := by
        simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hc
        simpa [Lane.VALID] using hc.2
      cases hm : (Lane.checkedAdd table (BitVec.ofNat 64 (j * 8))).bind (Lane.load mem) with
      | none => exact ih s n
      | some e =>
        simp only []
        generalize Lane.kernelLeaf len e = x
        generalize Lane.leafAttr x = o
        rcases x with ⟨pa, _ | _, w, _ | _, db⟩ | _ <;> rcases o with _ | d <;>
          first
          | exact ih s n
          | exact ⟨(ih (s.store page j d) (n + 1)).1, hf, (ih (s.store page j d) (n + 1)).2⟩

/-! The re-level choice. -/

theorem arr3 {α : Type} (a : Array α) (h : a.size = 3) : ∃ x y z, a = #[x, y, z] := by
  rcases a with ⟨l⟩
  match l, h with
  | [x, y, z], _ => exact ⟨x, y, z, rfl⟩

theorem missing_of_root {s : State} (hz : ∀ j, s.load 0 j = 0) (va : Word) :
    s.missing va = ROOT := by
  unfold State.missing
  show State.missing.go s va 3 0 = 3
  simp only [State.missing.go, hz, State.child_zero]

/-- `would_relevel` is `leaf_table`'s re-level condition, for a pool with its three levels. -/
theorem would_relevel_eq {s : State} (h : s.Shape) (va : Word) :
    s.wouldRelevel va = s.relevels va := by
  have hm : s.missing va ≤ 3 := missing_le s va ROOT 0
  obtain ⟨f0, f1, f2, hf⟩ := arr3 s.free h.freeSize
  obtain ⟨u0, u1, u2, hu⟩ := arr3 s.used h.usedSize
  unfold State.wouldRelevel State.relevels State.dropForRoom
  by_cases h1 : s.fits (s.missing va) = true
  · simp [h1]
  · have h1f : s.fits (s.missing va) = false := by simpa using h1
    by_cases h2 : s.free.all (·.isEmpty) = true
    · have hfe : f0 = #[] ∧ f1 = #[] ∧ f2 = #[] := by rw [hf] at h2; simpa using h2
      obtain ⟨rfl, rfl, rfl⟩ := hfe
      have hfit : ∀ n, s.fits n = decide (((List.take n [(#[] : Array Nat), #[], #[]]).filter
          (·.isEmpty)).length ≤ s.pages - s.next) := fun n => by
        unfold State.fits; rw [hf]
      have hlt : s.pages - s.next < s.missing va := by
        rw [hfit] at h1f
        rcases (by omega : s.missing va = 0 ∨ s.missing va = 1 ∨ s.missing va = 2 ∨
          s.missing va = 3) with e | e | e | e <;> rw [e] at h1f ⊢ <;> simp at h1f <;> omega
      simp only [h1f, h2, Bool.not_false, Bool.true_and, Bool.not_true, Bool.false_eq_true,
        ite_false, ite_true]
      unfold clearAll
      by_cases h3 : s.used.all (·.isEmpty) = true
      · have hue : u0 = #[] ∧ u1 = #[] ∧ u2 = #[] := by rw [hu] at h3; simpa using h3
        obtain ⟨rfl, rfl, rfl⟩ := hue
        simp only [h3, ite_true]
        show _ = !s.fits (s.missing va)
        rw [h1f, hu]
        simp
        omega
      · simp only [h3, Bool.false_eq_true, ite_false]
        rw [missing_of_root ?hz va]
        · unfold State.fits
          simp only [State.zero, hf, hu]
          simp only [ROOT, List.take, Array.toList_map, Array.toList_zip, List.zip, List.zipWith,
            List.map, Array.empty_append, List.size_toArray]
          simp [← decide_not, Nat.not_le]
        · intro j
          exact (by rw [State.load_zero, ite_eq_left rfl] : (s.zero 0).load 0 j = 0)
    · simp [h1f, h2]

/-! Fills. -/

/-- `leafTable`'s descent's stores: for each table it makes, the new page's `zero`, then the store
that links it. -/
def descendStores (va : Word) : State → Nat → Nat → List Store
  | _, 0, _ => []
  | s, l + 1, page =>
    let i := (Lane.index va (l + 1)).toNat
    match s.child (s.load page i) with
    | some c => descendStores va s l c
    | none =>
      match s.alloc l with
      | (_, none) => []
      | (s1, some c) =>
        zeroStores c ++ ⟨page, i, Fence.poolTableDesc s1.poolIpa c⟩ ::
          descendStores va (s1.store page i (Fence.poolTableDesc s1.poolIpa c)) l c

theorem alloc_same {s s1 : State} {l c : Nat} (h : s.Shape) (ha : s.alloc l = (s1, some c)) :
    (s.apply (zeroStores c)).SamePool s1 := by
  obtain ⟨-, -, -, hld, hipa, hpages, -⟩ := alloc_effect h ha
  exact SamePool.trans (zeroStores_apply h c)
    ⟨hipa.symm, hpages.symm, fun q j => by rw [State.load_zero, hld]⟩

theorem descendStores_apply (va : Word) : ∀ (l : Nat) (t : State) (page : Nat), t.Shape →
    (t.apply (descendStores va t l page)).SamePool (leafTable.descend va t l page).1 := by
  intro l
  induction l with
  | zero => intro t page _; exact SamePool.refl t
  | succ l ih =>
    intro t page ht
    simp only [descendStores, leafTable.descend]
    cases hch : t.child (t.load page (Lane.index va (l + 1)).toNat) with
    | some c => exact ih t c ht
    | none =>
      cases ha : t.alloc l with
      | mk s1 r1 =>
        cases r1 with
        | none =>
          obtain ⟨rfl, -⟩ := State.alloc_none ha
          exact SamePool.refl _
        | some c =>
          have hsh1 := (alloc_effect ht ha).2.1
          simp only []
          rw [apply_append, apply_cons]
          have hs0 := apply_shape ht (zeroStores c)
          have h2 := SamePool.store hs0 hsh1 (alloc_same ht ha) page (Lane.index va (l + 1)).toNat
            (Fence.poolTableDesc s1.poolIpa c)
          exact SamePool.trans (SamePool.apply (State.store_shape hs0 _ _ _)
            (State.store_shape hsh1 _ _ _) h2 _) (ih _ c (State.store_shape hsh1 _ _ _))

/-- Every image during the descent from `t` is inert over `t` or over a later state of the
descent, each with `Core`. -/
theorem descend_covers {len : Word} {s s' : State} {keep : Prop} (va : Word) :
    ∀ (l : Nat) (t : State) (page : Nat), l ≤ ROOT → Core len t →
      t.tableAt va (ROOT - l) = some page →
      (∀ p k, s.HasLevel p k → t.HasLevel p k) →
      (∀ p k, (leafTable.descend va t l page).1.HasLevel p k → s'.HasLevel p k) →
      (keep → (∀ va' n p, n ≤ ROOT → s.tableAt va' n = some p → t.tableAt va' n = some p) ∧
        NoNew s t) →
      Prefixes (Covers len s s' keep) t (descendStores va t l page) := by
  intro l
  induction l with
  | zero =>
    intro t page _ hc _ hst hend hk
    exact Prefixes.nil ⟨t, hc, Inert.refl t, hst, hend,
      fun h => ⟨(hk h).1, fun va d hd => Or.inl ((hk h).2 va d hd)⟩⟩
  | succ l ih =>
    intro t page hl hc hp hst hend hk
    have hts : ∀ p k, t.HasLevel p k → s'.HasLevel p k := fun p k h =>
      hend p k ((descend_spec va (l + 1) t page hl hc hp).2.2.2.2.1 p k h)
    have hself : ∀ u, Inert u t → Covers len s s' keep u := fun u hu =>
      ⟨t, hc, hu, hst, hts, fun h => ⟨(hk h).1, fun va d hd => Or.inl ((hk h).2 va d hd)⟩⟩
    have htab : ∀ c, t.child (t.load page (Lane.index va (l + 1)).toNat) = some c →
        t.tableAt va (ROOT - l) = some c := by
      intro c h2
      have e : ROOT - l = ROOT - (l + 1) + 1 := by omega
      rw [e, State.tableAt_succ, hp, Option.bind_some,
        show ROOT - (ROOT - (l + 1)) = l + 1 by omega]
      exact h2
    simp only [descendStores]
    cases hch : t.child (t.load page (Lane.index va (l + 1)).toNat) with
    | some c =>
      refine ih t c (by omega) hc (htab c hch) hst (fun p k h => hend p k ?_) hk
      simp only [leafTable.descend, hch]
      exact h
    | none =>
      cases ha : t.alloc l with
      | mk s1 r1 =>
        cases r1 with
        | none => exact Prefixes.nil (hself t (Inert.refl t))
        | some c =>
          simp only []
          obtain ⟨hc2, hk2, -, -, hlev, -, -, -, -, -, htab2, -⟩ := descend_step hl hc hp hch ha
          have hz := zeroStores_bit0 c
          have hs0 := apply_shape hc.shape (zeroStores c)
          have hsh1 := (alloc_effect hc.shape ha).2.1
          refine Prefixes.append (fun n => hself _ (inert_of_zeros hc.shape
            fun st h => hz st (List.mem_of_mem_take h))) ?_
          refine Prefixes.cons (hself _ (inert_of_zeros hc.shape hz)) ?_
          have h2 := SamePool.store hs0 hsh1 (alloc_same hc.shape ha) page
            (Lane.index va (l + 1)).toNat (Fence.poolTableDesc s1.poolIpa c)
          refine Prefixes.same Covers.same (State.store_shape hs0 _ _ _)
            (State.store_shape hsh1 _ _ _) h2 ?_
          refine ih _ c (by omega) hc2 htab2 (fun p k h => hlev p k (hst p k h)) ?_ ?_
          · intro p k h
            apply hend
            simp only [leafTable.descend, hch, ha]
            exact h
          · intro h
            obtain ⟨h1', h2'⟩ := hk h
            exact ⟨fun va' n p hn hp' => hk2.1 va' n p hn (h1' va' n p hn hp'),
              h2'.trans (descend_step_noNew hl hc hp ha)⟩

/-- The state `leafTable` descends from when it does not re-level. -/
def midOf (s : State) (va : Word) : State :=
  if s.fits (s.missing va) then s else s.dropForRoom

theorem leafTable_midOf (s : State) (va : Word) :
    leafTable s va =
      if s.relevels va = true then (s.dropForRoom.relevel, .relevelled)
      else leafTable.found (leafTable.descend va (midOf s va) ROOT 0) := by
  have e : leafTable s va =
      if s.fits (s.missing va) = true then leafTable.found (leafTable.descend va s ROOT 0)
      else if s.dropForRoom.fits (s.dropForRoom.missing va) = true then
        leafTable.found (leafTable.descend va s.dropForRoom ROOT 0)
      else (s.dropForRoom.relevel, .relevelled) := rfl
  rw [e]
  unfold midOf State.relevels
  by_cases h1 : s.fits (s.missing va) = true
  · simp [h1]
  · by_cases h2 : s.dropForRoom.fits (s.dropForRoom.missing va) = true
    · simp [h1, h2]
    · simp [h1, h2]

/-- The stores `leafTable` makes before it descends, or stops: the drop for room's clear of the
root, then the re-level's. All of them are zeros (`preStores_zero`). -/
def preStores (s : State) (va : Word) : List Store :=
  if s.fits (s.missing va) then []
  else
    (if s.free.all (·.isEmpty) then clearAllStores s else []) ++
      (if s.dropForRoom.fits (s.dropForRoom.missing va) then [] else zeroStores 0)

theorem preStores_zero (s : State) (va : Word) : ∀ st ∈ preStores s va, st.value = 0 := by
  intro st h
  unfold preStores at h
  split at h
  · cases h
  · rcases List.mem_append.mp h with h | h
    · split at h
      · exact clearAllStores_zero s st h
      · cases h
    · split at h
      · cases h
      · exact zeroStores_zero 0 st h

theorem preStores_apply {s : State} (h : s.Shape) (va : Word) :
    (s.apply (preStores s va)).SamePool
      (if s.relevels va = true then s.dropForRoom.relevel else midOf s va) := by
  unfold preStores midOf State.relevels
  by_cases h1 : s.fits (s.missing va) = true
  · simp only [h1, ite_true, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false]
    exact SamePool.refl s
  · have h1f : s.fits (s.missing va) = false := by simpa using h1
    have hd : (s.apply (if s.free.all (·.isEmpty) then clearAllStores s else [])).SamePool
        s.dropForRoom := by
      unfold State.dropForRoom
      by_cases h2 : s.free.all (·.isEmpty) = true
      · rw [ite_eq_left h2, ite_eq_left h2]
        exact SamePool.trans (clearAllStores_apply h) ⟨rfl, rfl, fun _ _ => rfl⟩
      · rw [ite_eq_right h2, ite_eq_right h2]
        exact SamePool.refl s
    by_cases h3 : s.dropForRoom.fits (s.dropForRoom.missing va) = true
    · simp only [h1f, h3, ite_true, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false,
        List.append_nil]
      exact hd
    · have h3f : s.dropForRoom.fits (s.dropForRoom.missing va) = false := by simpa using h3
      simp only [h1f, h3f, ite_true, Bool.not_false, Bool.and_true, Bool.false_eq_true, ite_false,
        apply_append]
      exact SamePool.trans (zeroStores_apply (apply_shape h _) 0)
        (SamePool.trans (SamePool.zero hd 0) ⟨rfl, rfl, fun _ _ => rfl⟩)

/-- Without a re-level, `leafTable` descends from the state as it was, or, when the path does not
fit, from the tree dropped for room. -/
theorem mid_cases {s : State} {va : Word} (h : s.relevels va = false) :
    (s.fits (s.missing va) = true ∧ midOf s va = s ∧ preStores s va = []) ∨
    (s.fits (s.missing va) = false ∧ s.free.all (·.isEmpty) = true ∧
      midOf s va = { (clearAll s).1 with dropped := true } ∧
      preStores s va = clearAllStores s) := by
  unfold State.relevels at h
  unfold midOf preStores
  by_cases h1 : s.fits (s.missing va) = true
  · exact Or.inl ⟨h1, by rw [ite_eq_left h1], by rw [ite_eq_left h1]⟩
  · have h1f : s.fits (s.missing va) = false := by simpa using h1
    rw [h1f] at h
    simp only [Bool.not_false, Bool.true_and, Bool.not_eq_false'] at h
    have h2 : s.free.all (·.isEmpty) = true := by
      refine Decidable.byContradiction fun h2 => ?_
      have e : s.dropForRoom = s := by unfold State.dropForRoom; rw [ite_eq_right h2]
      rw [e, h1f] at h
      cases h
    have e : s.dropForRoom = { (clearAll s).1 with dropped := true } := by
      unfold State.dropForRoom; rw [ite_eq_left h2]
    refine Or.inr ⟨h1f, h2, ?_, ?_⟩
    · rw [ite_eq_right h1, e]
    · rw [ite_eq_right h1, ite_eq_left h, ite_eq_left h2, List.append_nil]

/-- What the state `leafTable` descends from keeps, without a re-level. -/
theorem mid_keeps {len : Word} {s : State} (hinv : Inv len s) {va : Word}
    (h : s.relevels va = false) :
    Core len (midOf s va) ∧ (∀ p k, s.HasLevel p k → (midOf s va).HasLevel p k) ∧
      (midOf s va).relevelled = s.relevelled ∧ (midOf s va).next = s.next ∧
      (s.apply (preStores s va)).SamePool (midOf s va) := by
  have hpre := preStores_apply hinv.1.shape va
  rw [ite_eq_right (by rw [h]; decide)] at hpre
  have hc := hinv.core
  obtain ⟨hca, hlev, hnext, -, -, -, -, hrl, -⟩ := clearAll_spec hc
  refine ⟨(mid_spec hinv ?_).1, ?_, ?_, ?_, hpre⟩
  · rcases mid_cases h with ⟨-, e, -⟩ | ⟨-, -, e, -⟩
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
  all_goals rcases mid_cases h with ⟨-, e, -⟩ | ⟨-, -, e, -⟩ <;> rw [e]
  · exact fun _ _ h => h
  · exact fun p k h' => (hlev p k).mpr h'
  · exact hrl
  · exact hnext

theorem fillGroup_poolOnly (mem : Word → Option Word) (len table : Word) (page i : Nat)
    (s : State) : PoolOnly s (fillGroup mem len table page i s).1 := by
  rw [(fillGroup_stores mem len table page i s).1]
  exact apply_poolOnly _ _

/-- `fill`'s stores, in the code's order. A re-levelling fill makes only `preStores`. -/
def fillStores (mem : Word → Option Word) (len pgd va : Word) (a : Access) (s : State) :
    List Store :=
  match Lane.leafEntry mem pgd va with
  | none => []
  | some (table, e) =>
    let w := Lane.kernelLeaf len e
    match (Lane.leafAttr w).filter (fun _ => w.allows a) with
    | none => []
    | some want =>
      if s.relevels va = true then preStores s va
      else
        preStores s va ++ descendStores va (midOf s va) ROOT 0 ++
          match leafTable.descend va (midOf s va) ROOT 0 with
          | (_, none) => []
          | (t, some page) =>
            ⟨page, (Lane.index va 0).toNat, want⟩ ::
              groupStores mem len table page (Lane.index va 0).toNat
                (List.range' ((Lane.index va 0).toNat / BATCH * BATCH) BATCH)
                (t.store page (Lane.index va 0).toNat want)

/-- `fill` and its stores, unfolded: nothing; a re-level; or the descent from `midOf` to `t`, then
for a leaf table `page` the leaf's store and `fill_group`'s. -/
theorem fill_cases (mem : Word → Option Word) (len pgd va : Word) (a : Access) (s : State) :
    ((fill mem len pgd va a s).1 = s ∧ fillStores mem len pgd va a s = []) ∨
    (s.relevels va = true ∧ fill mem len pgd va a s = (s.dropForRoom.relevel, .relevelled) ∧
      fillStores mem len pgd va a s = preStores s va) ∨
    s.relevels va = false ∧
    ∃ table want t r, leafTable.descend va (midOf s va) ROOT 0 = (t, r) ∧
      ((r = none ∧ (fill mem len pgd va a s).1 = t ∧
          fillStores mem len pgd va a s =
            preStores s va ++ descendStores va (midOf s va) ROOT 0 ++ []) ∨
       ∃ page, r = some page ∧
          (fill mem len pgd va a s).1 =
            { (fillGroup mem len table page (Lane.index va 0).toNat
                (t.store page (Lane.index va 0).toNat want)).1 with
              batched := (fillGroup mem len table page (Lane.index va 0).toNat
                (t.store page (Lane.index va 0).toNat want)).1.batched +
                (fillGroup mem len table page (Lane.index va 0).toNat
                  (t.store page (Lane.index va 0).toNat want)).2 } ∧
          fillStores mem len pgd va a s =
            preStores s va ++ descendStores va (midOf s va) ROOT 0 ++
              ⟨page, (Lane.index va 0).toNat, want⟩ ::
                groupStores mem len table page (Lane.index va 0).toNat
                  (List.range' ((Lane.index va 0).toNat / BATCH * BATCH) BATCH)
                  (t.store page (Lane.index va 0).toNat want)) := by
  unfold fill fillStores
  cases hle : Lane.leafEntry mem pgd va with
  | none => exact Or.inl ⟨rfl, rfl⟩
  | some te =>
    obtain ⟨table, e⟩ := te
    simp only []
    cases hf : (Lane.leafAttr (Lane.kernelLeaf len e)).filter
        (fun _ => (Lane.kernelLeaf len e).allows a) with
    | none => exact Or.inl ⟨rfl, rfl⟩
    | some want =>
      simp only []
      rw [leafTable_midOf]
      by_cases hrel : s.relevels va = true
      · rw [ite_eq_left hrel, ite_eq_left hrel]
        exact Or.inr (Or.inl ⟨hrel, rfl, rfl⟩)
      rw [ite_eq_right hrel, ite_eq_right hrel]
      cases hd : leafTable.descend va (midOf s va) ROOT 0 with
      | mk t r =>
        refine Or.inr (Or.inr ⟨by simpa using hrel, table, want, t, r, rfl, ?_⟩)
        cases r with
        | none => exact Or.inl ⟨rfl, rfl, rfl⟩
        | some page =>
          refine Or.inr ⟨page, rfl, ?_, rfl⟩
          simp only [leafTable.found]
          generalize fillGroup mem len table page (Lane.index va 0).toNat
            (t.store page (Lane.index va 0).toNat want) = g
          obtain ⟨g1, g2⟩ := g
          simp only []
          split <;> rfl

/-- Without a re-level, a fill keeps every page with a level at its level, keeps the re-level
flag and does not lower `next`. -/
theorem fill_keeps {len : Word} {s : State} (hinv : Inv len s) (mem : Word → Option Word)
    (pgd va : Word) (a : Access) (hrl : s.wouldRelevel va = false) :
    (∀ p k, s.HasLevel p k → (fill mem len pgd va a s).1.HasLevel p k) ∧
      (fill mem len pgd va a s).1.relevelled = s.relevelled ∧
      s.next ≤ (fill mem len pgd va a s).1.next := by
  have hrel : s.relevels va = false := by rw [← would_relevel_eq hinv.1.shape]; exact hrl
  obtain ⟨hcm, hsm, hrm, hnm, -⟩ := mid_keeps hinv hrel
  rcases fill_cases mem len pgd va a s with ⟨e, -⟩ | ⟨h, -⟩ | ⟨-, table, want, t, r, hd, hr⟩
  · rw [e]
    exact ⟨fun _ _ h => h, rfl, Nat.le_refl _⟩
  · rw [hrel] at h
    cases h
  · obtain ⟨-, -, -, hnext, hlev, -, -, -, hrl', -, -⟩ :=
      descend_spec va ROOT (midOf s va) 0 (Nat.le_refl _) hcm rfl
    rw [hd] at hnext hlev hrl'
    rcases hr with ⟨-, e, -⟩ | ⟨page, -, e, -⟩
    · rw [e]
      exact ⟨fun p k h => hlev p k (hsm p k h), hrl'.trans hrm, by rw [← hnm]; exact hnext⟩
    · rw [e]
      have hpo := (PoolOnly.store (PoolOnly.refl t) page (Lane.index va 0).toNat want).trans
        (fillGroup_poolOnly mem len table page (Lane.index va 0).toNat
          (t.store page (Lane.index va 0).toNat want))
      refine ⟨fun p k h => (hpo.hasLevel p k).mpr (hlev p k (hsm p k h)),
        hpo.2.2.2.2.2.2.trans (hrl'.trans hrm), ?_⟩
      show s.next ≤ (fillGroup mem len table page (Lane.index va 0).toNat
        (t.store page (Lane.index va 0).toNat want)).1.next
      rw [hpo.2.2.1, ← hnm]
      exact hnext

/-- Applying `fillStores` gives the fill's pool. -/
theorem fillStores_apply {len : Word} {s : State} (hinv : Inv len s) (mem : Word → Option Word)
    (pgd va : Word) (a : Access) :
    (s.apply (fillStores mem len pgd va a s)).SamePool (fill mem len pgd va a s).1 := by
  have hsh := hinv.1.shape
  rcases fill_cases mem len pgd va a s with ⟨e1, e2⟩ | ⟨hrel, e1, e2⟩ |
    ⟨hrel, table, want, t, r, hd, hr⟩
  · rw [e1, e2]
    exact SamePool.refl s
  · rw [e1, e2]
    have h := preStores_apply hsh va
    rwa [ite_eq_left hrel] at h
  · obtain ⟨hcm, -, -, -, hpre⟩ := mid_keeps hinv hrel
    have hdesc := descendStores_apply va ROOT (midOf s va) 0 hcm.shape
    have hct := (descend_spec va ROOT (midOf s va) 0 (Nat.le_refl _) hcm rfl).1
    rw [hd] at hdesc hct
    have hu := apply_shape hsh (preStores s va)
    have h1 : ((s.apply (preStores s va)).apply
        (descendStores va (midOf s va) ROOT 0)).SamePool t :=
      SamePool.trans (SamePool.apply hu hcm.shape hpre _) hdesc
    rcases hr with ⟨-, e1, e2⟩ | ⟨page, -, e1, e2⟩
    · rw [e1, e2, apply_append, apply_append]
      exact h1
    · rw [e1, e2, apply_append, apply_append, apply_cons]
      have hu2 := apply_shape hu (descendStores va (midOf s va) ROOT 0)
      have h2 := SamePool.store hu2 hct.shape h1 page (Lane.index va 0).toNat want
      refine SamePool.trans (SamePool.apply (State.store_shape hu2 _ _ _)
        (State.store_shape hct.shape _ _ _) h2 _) ?_
      rw [← (fillGroup_stores mem len table page (Lane.index va 0).toNat
        (t.store page (Lane.index va 0).toNat want)).1]
      exact ⟨rfl, rfl, fun _ _ => rfl⟩

/-- A fill that re-levels the pool stores only zeros and maps nothing: every pool word after it is
the word before it or 0, and no address has a leaf. It is a fill `would_relevel` is true for. -/
theorem fill_relevels {len : Word} {s : State} (hinv : Inv len s) (mem : Word → Option Word)
    (pgd va : Word) (a : Access) (h : (fill mem len pgd va a s).2 = .relevelled) :
    s.wouldRelevel va = true ∧ (fill mem len pgd va a s).1 = s.dropForRoom.relevel ∧
      fillStores mem len pgd va a s = preStores s va ∧
      (∀ st ∈ fillStores mem len pgd va a s, st.value = 0) ∧
      Zeroed (fill mem len pgd va a s).1 s ∧
      ∀ va', (fill mem len pgd va a s).1.leafOf va' = none := by
  have hsh := hinv.1.shape
  have hcase : s.relevels va = true ∧
      fill mem len pgd va a s = (s.dropForRoom.relevel, .relevelled) := by
    unfold fill at h ⊢
    cases hle : Lane.leafEntry mem pgd va with
    | none => rw [hle] at h; cases h
    | some te =>
      obtain ⟨table, e⟩ := te
      rw [hle] at h
      dsimp only at h ⊢
      cases hf : (Lane.leafAttr (Lane.kernelLeaf len e)).filter
          (fun _ => (Lane.kernelLeaf len e).allows a) with
      | none => rw [hf] at h; cases h
      | some want =>
        rw [hf] at h
        dsimp only at h ⊢
        rw [leafTable_midOf] at h ⊢
        by_cases hrel : s.relevels va = true
        · rw [ite_eq_left hrel]
          exact ⟨hrel, rfl⟩
        · exfalso
          rw [ite_eq_right hrel] at h
          generalize leafTable.descend va (midOf s va) ROOT 0 = t at h
          obtain ⟨t, _ | page⟩ := t
          · cases h
          · simp only [leafTable.found] at h
            split at h <;> cases h
  obtain ⟨hrel, e⟩ := hcase
  have hst : fillStores mem len pgd va a s = preStores s va := by
    rcases fill_cases mem len pgd va a s with ⟨e1, -⟩ | ⟨-, -, e2⟩ | ⟨h0, -⟩
    · -- A state equal to its own re-level still stores what `preStores` says.
      unfold fillStores
      unfold fill at h
      cases hle : Lane.leafEntry mem pgd va with
      | none => rw [hle] at h; cases h
      | some te =>
        obtain ⟨table, e'⟩ := te
        rw [hle] at h
        dsimp only at h ⊢
        cases hf : (Lane.leafAttr (Lane.kernelLeaf len e')).filter
            (fun _ => (Lane.kernelLeaf len e').allows a) with
        | none => rw [hf] at h; cases h
        | some want => exact ite_eq_left hrel
    · exact e2
    · rw [hrel] at h0; cases h0
  have hz := fillStores_apply hinv mem pgd va a
  rw [hst] at hz
  have hzd := (SamePool.zeroed (SamePool.symm hz)).trans
    (zeroed_of_zeros hsh (preStores_zero s va))
  refine ⟨by rw [would_relevel_eq hsh]; exact hrel, by rw [e], hst,
    by rw [hst]; exact preStores_zero s va, hzd, fun va' => ?_⟩
  rw [e]
  refine noLeaf_of_root (fun j => ?_) va'
  show (s.dropForRoom.zero 0).load 0 j = 0
  rw [State.load_zero, ite_eq_left rfl]

/-- Every image during a fill without a re-level is inert over a state with `Core` between the
fill's ends; when the path fits, that state keeps the old tables and has only old or new leaves. -/
theorem fill_covers {len : Word} {s : State} (hinv : Inv len s) (mem : Word → Option Word)
    (pgd va : Word) (a : Access) (hrl : s.wouldRelevel va = false) :
    Prefixes (Covers len s (fill mem len pgd va a s).1 (s.fits (s.missing va) = true)) s
      (fillStores mem len pgd va a s) := by
  have hc := hinv.core
  have hsh := hinv.1.shape
  have hrel : s.relevels va = false := by rw [← would_relevel_eq hsh]; exact hrl
  have hkl := (fill_keeps hinv mem pgd va a hrl).1
  have hcore' : Core len (fill mem len pgd va a s).1 :=
    (inv_fill mem pgd va a hinv (Prod.eta _).symm).1.core
  obtain ⟨hcm, hsm, -, -, hpre⟩ := mid_keeps hinv hrel
  have hmid : s.fits (s.missing va) = true → midOf s va = s := fun h => by
    rcases mid_cases hrel with ⟨-, e, -⟩ | ⟨e, -⟩
    · exact e
    · rw [h] at e; cases e
  rcases fill_cases mem len pgd va a s with ⟨e1, e2⟩ | ⟨h, -⟩ | ⟨-, table, want, t, r, hd, hr⟩
  · rw [e2]
    exact Prefixes.nil ⟨s, hc, Inert.refl s, fun _ _ h => h, hkl,
      fun _ => ⟨fun _ _ _ _ h => h, fun _ _ h => Or.inl h⟩⟩
  · rw [hrel] at h
    cases h
  generalize hs' : (fill mem len pgd va a s).1 = s' at hkl hcore' hr
  have hpreP : Prefixes (Covers len s s' (s.fits (s.missing va) = true)) s (preStores s va) := by
    rcases mid_cases hrel with ⟨-, -, e⟩ | ⟨-, -, -, e⟩
    · rw [e]
      exact Prefixes.nil ⟨s, hc, Inert.refl s, fun _ _ h => h, hkl,
        fun _ => ⟨fun _ _ _ _ h => h, fun _ _ h => Or.inl h⟩⟩
    · rw [e]
      exact covers_zeros hc hkl (clearAllStores_zero s)
  obtain ⟨hct, hkt, -, -, hlev, -, -, -, -, -, hres⟩ :=
    descend_spec va ROOT (midOf s va) 0 (Nat.le_refl _) hcm rfl
  rw [hd] at hct hkt hlev hres
  have hts' : ∀ p k, t.HasLevel p k → s'.HasLevel p k := by
    rcases hr with ⟨-, e, -⟩ | ⟨page, -, e, -⟩
    · rw [e]; exact fun _ _ h => h
    · rw [e]
      exact fun p k h => ((PoolOnly.store (PoolOnly.refl t) page (Lane.index va 0).toNat want).trans
        (fillGroup_poolOnly mem len table page (Lane.index va 0).toNat
          (t.store page (Lane.index va 0).toNat want))).hasLevel p k |>.mpr h
  have hdesc : Prefixes (Covers len s s' (s.fits (s.missing va) = true)) (midOf s va)
      (descendStores va (midOf s va) ROOT 0) := by
    refine descend_covers va ROOT (midOf s va) 0 (Nat.le_refl _) hcm rfl hsm ?_ ?_
    · rw [hd]; exact hts'
    · intro h
      rw [hmid h]
      exact ⟨fun _ _ _ _ h => h, NoNew.refl s⟩
  have hdesc' := Prefixes.same Covers.same (apply_shape hsh _) hcm.shape hpre hdesc
  have hall : Covers len s s' (s.fits (s.missing va) = true)
      (s.apply (preStores s va ++ descendStores va (midOf s va) ROOT 0)) := by
    rw [apply_append]; exact hdesc'.all
  rcases hr with ⟨-, -, e2⟩ | ⟨page, rfl, e1, e2⟩
  · rw [e2]
    exact Prefixes.append (Prefixes.append hpreP hdesc') (Prefixes.nil hall)
  rw [e2]
  refine Prefixes.append (Prefixes.append hpreP hdesc') (Prefixes.cons hall ?_)
  have hu2 := apply_shape hsh (preStores s va ++ descendStores va (midOf s va) ROOT 0)
  have hdt := descendStores_apply va ROOT (midOf s va) 0 hcm.shape
  rw [hd] at hdt
  have h1 : (s.apply (preStores s va ++ descendStores va (midOf s va) ROOT 0)).SamePool t := by
    rw [apply_append]
    exact SamePool.trans (SamePool.apply (apply_shape hsh _) hcm.shape hpre _) hdt
  have h2 := SamePool.store hu2 hct.shape h1 page (Lane.index va 0).toNat want
  refine Prefixes.same Covers.same (State.store_shape hu2 _ _ _) (State.store_shape hct.shape _ _ _)
    h2 ?_
  obtain ⟨hfg, hfresh⟩ := fillGroup_stores mem len table page (Lane.index va 0).toNat
    (t.store page (Lane.index va 0).toNat want)
  have hts1 := State.store_shape hct.shape page (Lane.index va 0).toNat want
  have hload : ∀ q j, s'.load q j = ((t.store page (Lane.index va 0).toNat want).apply
      (groupStores mem len table page (Lane.index va 0).toNat
        (List.range' ((Lane.index va 0).toNat / BATCH * BATCH) BATCH)
        (t.store page (Lane.index va 0).toNat want))).load q j := by
    intro q j; rw [e1, ← hfg]; rfl
  have hipa' : s'.poolIpa = t.poolIpa := by
    rw [e1]; show (fillGroup _ _ _ _ _ _).1.poolIpa = _; rw [hfg]; exact (apply_poolOnly _ _).1
  have hpages' : s'.pages = t.pages := by
    rw [e1]; show (fillGroup _ _ _ _ _ _).1.pages = _; rw [hfg]; exact (apply_poolOnly _ _).2.1
  intro n
  refine ⟨s', hcore', ⟨(apply_poolOnly _ _).1.trans hipa'.symm,
    (apply_poolOnly _ _).2.1.trans hpages'.symm, fun q k _ j => ?_⟩, hkl, fun _ _ h => h,
    fun hk => ⟨fun va' m p hm hp => ?_, fun _ _ h => Or.inr h⟩⟩
  · rw [hload q j]
    exact fresh_take hts1 hfresh n q j
  · have hpt := hkt.1 va' m p hm (by rw [hmid hk]; exact hp)
    rw [tableAt_eq_of_tables hct hipa' hpages' (fun q k j hq hk0 => ?_) va' m hm]
    · exact hpt
    have hpg : t.HasLevel page 0 :=
      (State.tableAt_live hct va ROOT page (Nat.le_refl _) (hres page rfl)).hasLevel
    have hne : page ≠ q := fun e => by
      have := hct.lists.unique hpg (by rw [e]; exact hq.hasLevel)
      omega
    rw [hload q j, load_apply_other hts1 (fun st hst => by
      rw [groupStores_page mem len table page _ _ _ st hst]; exact hne),
      load_store_any hct.shape, ite_eq_right fun e => hne e.1]

/-! The host operations ring mode allows while the ring vCPU may walk. -/

/-- A host operation on the pool that the ring vCPU's walks may see store by store: a fill, a
range clear (`set_pgd`'s and the code-page clears are range clears or clears of everything), a
clear of everything. -/
inductive Op
  | fill (mem : Word → Option Word) (pgd va : Word) (a : Access)
  | clearRange (b e : Word)
  | clearAll

/-- The operation's resulting shadow state. -/
def Op.run (len : Word) (s : State) : Op → State
  | .fill mem pgd va a => (Shadow.fill mem len pgd va a s).1
  | .clearRange b e => (Shadow.clearRange b e s).1
  | .clearAll => (Shadow.clearAll s).1

/-- The operation's stores, in the code's order. -/
def Op.stores (len : Word) (s : State) : Op → List Store
  | .fill mem pgd va a => fillStores mem len pgd va a s
  | .clearRange b e => clearRangeStores b e s
  | .clearAll => clearAllStores s

/-- Allowed while the ring vCPU may walk: a fill only if it would not re-level. -/
def Op.Ok (s : State) : Op → Prop
  | .fill _ _ va _ => s.wouldRelevel va = false
  | _ => True

/-- The operation keeps the tree: a fill only if `va`'s path fits, so it does not drop the tree
for room. -/
def Op.KeepsTree (s : State) : Op → Prop
  | .fill _ _ va _ => s.fits (s.missing va) = true
  | _ => True

/-- Applying an operation's stores gives its pool. -/
theorem stores_apply {len : Word} {s : State} (hinv : Inv len s) (op : Op) :
    (s.apply (op.stores len s)).SamePool (op.run len s) := by
  cases op with
  | fill mem pgd va a => exact fillStores_apply hinv mem pgd va a
  | clearRange b e =>
    rw [Op.stores, Op.run, ← (clearRangeStores_spec b e s).1]
    exact SamePool.refl _
  | clearAll => exact clearAllStores_apply hinv.1.shape

theorem op_covers {len : Word} {s : State} (hinv : Inv len s) {op : Op} (hok : op.Ok s) :
    Prefixes (Covers len s (op.run len s) (op.KeepsTree s)) s (op.stores len s) := by
  cases op with
  | fill mem pgd va a => exact fill_covers hinv mem pgd va a hok
  | clearRange b e =>
    obtain ⟨h1, h2⟩ := clearRangeStores_spec b e s
    refine covers_zeros hinv.core (fun p k h => ?_) h2
    show (clearRange b e s).1.HasLevel p k
    rw [← h1]
    exact ((apply_poolOnly s _).hasLevel p k).mpr h
  | clearAll =>
    exact covers_zeros hinv.core (fun p k h => ((clearAll_spec hinv.core).2.1 p k).mpr h)
      (clearAllStores_zero s)

/-! The host's barriers among the stores. -/

/-- What the host does to the pool: a 64-bit store, or a `dsb ishst` on its core. -/
inductive Act
  | store (st : Store)
  | dsb
  deriving DecidableEq, Repr

/-- The stores among `l`, in order. -/
def Act.stores : List Act → List Store
  | [] => []
  | .store st :: l => st :: Act.stores l
  | .dsb :: l => Act.stores l

theorem Act.stores_append (l₁ l₂ : List Act) :
    Act.stores (l₁ ++ l₂) = Act.stores l₁ ++ Act.stores l₂ := by
  induction l₁ with
  | nil => rfl
  | cons a l ih => cases a <;> simp [Act.stores, ih]

theorem Act.stores_map (l : List Store) : Act.stores (l.map .store) = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [Act.stores, ih]

/-- `descendStores` with the `dsb ishst` `Shadow::alloc` runs after it zeroes a new table page
(`shadow.rs:789-794`): the zeros reach every walker before the store that links the page. -/
def descendActs (va : Word) : State → Nat → Nat → List Act
  | _, 0, _ => []
  | s, l + 1, page =>
    let i := (Lane.index va (l + 1)).toNat
    match s.child (s.load page i) with
    | some c => descendActs va s l c
    | none =>
      match s.alloc l with
      | (_, none) => []
      | (s1, some c) =>
        (zeroStores c).map .store ++ .dsb :: .store ⟨page, i, Fence.poolTableDesc s1.poolIpa c⟩ ::
          descendActs va (s1.store page i (Fence.poolTableDesc s1.poolIpa c)) l c

theorem descendActs_stores (va : Word) : ∀ (l : Nat) (s : State) (page : Nat),
    Act.stores (descendActs va s l page) = descendStores va s l page := by
  intro l
  induction l with
  | zero => intro _ _; rfl
  | succ l ih =>
    intro s page
    simp only [descendActs, descendStores]
    split
    · exact ih _ _
    · split
      · rfl
      · rw [Act.stores_append, Act.stores_map]
        simp only [Act.stores, ih]

/-- `fillStores` with `alloc`'s barriers, in the code's order. -/
def fillActs (mem : Word → Option Word) (len pgd va : Word) (a : Access) (s : State) :
    List Act :=
  match Lane.leafEntry mem pgd va with
  | none => []
  | some (table, e) =>
    let w := Lane.kernelLeaf len e
    match (Lane.leafAttr w).filter (fun _ => w.allows a) with
    | none => []
    | some want =>
      if s.relevels va = true then (preStores s va).map .store
      else
        (preStores s va).map .store ++ descendActs va (midOf s va) ROOT 0 ++
          List.map Act.store (match leafTable.descend va (midOf s va) ROOT 0 with
            | (_, none) => []
            | (t, some page) =>
              ⟨page, (Lane.index va 0).toNat, want⟩ ::
                groupStores mem len table page (Lane.index va 0).toNat
                  (List.range' ((Lane.index va 0).toNat / BATCH * BATCH) BATCH)
                  (t.store page (Lane.index va 0).toNat want))

theorem fillActs_stores (mem : Word → Option Word) (len pgd va : Word) (a : Access)
    (s : State) : Act.stores (fillActs mem len pgd va a s) = fillStores mem len pgd va a s := by
  unfold fillActs fillStores
  split
  · rfl
  · dsimp only
    split
    · rfl
    · split
      · exact Act.stores_map _
      · rw [Act.stores_append, Act.stores_append, Act.stores_map, descendActs_stores,
          Act.stores_map]

/-- The operation's stores and the host's barriers among them, in the code's order. Only a fill
has barriers: one after each new table page's zeros. -/
def Op.acts (len : Word) (s : State) : Op → List Act
  | .fill mem pgd va a => fillActs mem len pgd va a s
  | .clearRange b e => (clearRangeStores b e s).map .store
  | .clearAll => (clearAllStores s).map .store

theorem acts_stores (len : Word) (s : State) (op : Op) :
    Act.stores (op.acts len s) = op.stores len s := by
  cases op with
  | fill mem pgd va a => exact fillActs_stores mem len pgd va a s
  | clearRange b e => exact Act.stores_map _
  | clearAll => exact Act.stores_map _

/-- The pool images during `l` from `u`, oldest first: the image after each store, and `none` for
each barrier. -/
def actImages : State → List Act → List (Option State)
  | _, [] => []
  | u, .store st :: l =>
    some (u.store st.page st.index st.value) :: actImages (u.store st.page st.index st.value) l
  | u, .dsb :: l => none :: actImages u l

/-- Each image during `l` is the image after a prefix of `l`'s stores, so `ring_fill_walks`
applies to it. -/
theorem actImages_prefix : ∀ (l : List Act) (s img : State), some img ∈ actImages s l →
    ∃ n, img = s.apply ((Act.stores l).take n) := by
  intro l
  induction l with
  | nil => intro _ _ h; cases h
  | cons a l ih =>
    intro s img h
    cases a with
    | store st =>
      rcases List.mem_cons.mp h with h | h
      · exact ⟨1, by cases h; rfl⟩
      · obtain ⟨n, hn⟩ := ih _ _ h
        exact ⟨n + 1, by rw [hn]; rfl⟩
    | dsb =>
      rcases List.mem_cons.mp h with h | h
      · cases h
      · exact ih _ _ h

end Wall.Shadow

namespace Wall

open Shadow in
/-- Walks during a host operation in ring mode. The host changes the pool by 64-bit stores, and
the ring vCPU's walker may read the pool between any two of them. For a fill that would not
re-level (`would_relevel`; the code stops the ring vCPU before any other), a range clear, or a
clear of everything, from a shadow with the invariant, at the pool image `u` after every prefix of
the operation's stores (`Op.stores`, which give the operation's pool, `stores_apply`):

(a) every walk that starts at the root, or at any page with a level before the operation, reads at
each level a pool page with the level the walk expects there (a level it has after the operation
too), and ends in an invalid word or in a page descriptor at the last level that is not global,
has no Contiguous bit, and whose page lies inside the memory;

(b) unless a fill's path does not fit (it then drops the tree for room, leaving a flush by ASID
owed), a walk for `va` that starts at the table of the shadow's walk for `va` at its level (the
root at level 0, or the table below a walk entry that agreed with the shadow before the operation,
as `WalkOk` says) and ends in a leaf, ends in the shadow's leaf for `va` before the operation or
after it.

The image is one prefix of the stores, each word whole, old or new: a walk reads each entry
single-copy atomically, as the host's aligned 64-bit stores are (Arm ARM (DDI 0487), B2.2.1). A
walk whose words come from different images is, in `Wall/RingSys.lean`, fills from several images
joined by the walk entries they cache. -/
theorem ring_fill_walks {len : Word} {s : State} (hinv : Inv len s) {op : Op} (hok : op.Ok s)
    (n : Nat) :
    (∀ {va : Word} {k : Nat} {t : Word} {k' : Nat} {t' : Word} {p : Nat},
      s.HasLevel p (ROOT - k) → k ≤ ROOT → t.toNat = s.poolIpa.toNat + p * 4096 →
      Hw.Walks (s.apply ((op.stores len s).take n)).image va k t k' t' →
      ∃ p', (op.run len s).HasLevel p' (ROOT - k') ∧ k' ≤ ROOT ∧
        t'.toNat = s.poolIpa.toNat + p' * 4096 ∧
        ∀ d, Hw.read (s.apply ((op.stores len s).take n)).image va k' t' = some d →
          Hw.isLeaf k' d = true →
          k' = 3 ∧ Hw.global d = false ∧ d &&& Hw.CONTIGUOUS = 0 ∧
            (d &&& Hw.ADDR).setWidth 65 + 4096 ≤ len.setWidth 65) ∧
    (op.KeepsTree s → ∀ {va : Word}, Hw.inRange va = true →
      ∀ {k : Nat} {t : Word} {k' : Nat} {t' : Word} {p : Nat} {d : Word},
      k ≤ ROOT → s.tableAt (untag va) k = some p → t.toNat = s.poolIpa.toNat + p * 4096 →
      Hw.Walks (s.apply ((op.stores len s).take n)).image va k t k' t' →
      Hw.read (s.apply ((op.stores len s).take n)).image va k' t' = some d →
      Hw.isLeaf k' d = true →
      s.leafOf (untag va) = some d ∨ (op.run len s).leafOf (untag va) = some d) := by
  have hu := apply_shape hinv.1.shape ((op.stores len s).take n)
  have hipa := (apply_poolOnly s ((op.stores len s).take n)).1
  have hcov := op_covers hinv hok n
  exact ⟨fun hp hk ht hw => hcov.walks hu hipa hp hk ht hw,
    fun hkeep _ hva _ _ _ _ _ _ hk hp ht hw hr hl => hcov.leaf hu hkeep hipa hva hk hp ht hw hr hl⟩

open Shadow in
/-- `would_relevel` (`State.wouldRelevel`) is exactly `leaf_table`'s choice to re-level for `va`:
it equals the branch condition, and `leafTable` stops with the re-levelled pool, having written
nothing else, exactly when it is true; when it is false, `leafTable` descends from the state as it
was, or from the tree dropped for room. It needs only the pool's three level lists. -/
theorem would_relevel_exact {s : State} (h : s.Shape) (va : Word) :
    s.wouldRelevel va = s.relevels va ∧
    leafTable s va =
      if s.wouldRelevel va = true then (s.dropForRoom.relevel, .relevelled)
      else leafTable.found (leafTable.descend va
        (if s.fits (s.missing va) then s else s.dropForRoom) ROOT 0) := by
  refine ⟨would_relevel_eq h va, ?_⟩
  rw [leafTable_midOf, would_relevel_eq h]
  rfl

open Shadow in
/-- A fill that `would_relevel` says does not re-level keeps every page with a level at that
level, keeps the re-level flag (false stays false) and does not lower `next`, whatever it
returns. -/
theorem fill_keeps_levels {len : Word} {s : State} (hinv : Inv len s) (mem : Word → Option Word)
    (pgd va : Word) (a : Access) (hrl : s.wouldRelevel va = false) :
    (∀ p k, s.HasLevel p k → (fill mem len pgd va a s).1.HasLevel p k) ∧
      (fill mem len pgd va a s).1.relevelled = s.relevelled ∧
      s.next ≤ (fill mem len pgd va a s).1.next :=
  fill_keeps hinv mem pgd va a hrl

theorem ofWords_words (op : TlbOp) (old : List Word) :
    Tlb.ofWords ((Tlb.words op).raw old) =
      match op with
      | .pages p => if Tlb.MAX_PAGES < p.length then .asid else if p = [] then .none else .pages p
      | op => op := by
  cases op with
  | none => rfl
  | vm => rfl
  | asid => rfl
  | pages p =>
    simp only []
    by_cases hp : Tlb.MAX_PAGES < p.length
    · rw [ite_eq_left hp]
      have hw : Tlb.words (.pages p) = ⟨false, true, []⟩ := ite_eq_left hp
      rw [hw]
      rfl
    · rw [ite_eq_right hp]
      have hw : Tlb.words (.pages p) = ⟨false, false, p⟩ := ite_eq_right hp
      rw [hw]
      have hl : p.length < 2 ^ 64 := by simp only [Tlb.MAX_PAGES] at hp; omega
      have hc : (BitVec.ofNat 64 p.length).toNat = p.length := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hl
      unfold Tlb.ofWords Tlb.Words.raw
      simp only [Bool.false_eq_true, ite_false, ne_eq, not_true_eq_false, false_or, hc, hp]
      by_cases h0 : p = []
      · subst h0; rfl
      · have hz : BitVec.ofNat 64 p.length ≠ 0 := by
          intro e
          have := congrArg BitVec.toNat e
          rw [hc] at this
          exact h0 (List.length_eq_zero_iff.mp this)
        simp only [h0, ite_false, hz, List.take_left']

/-- Left orders read back and written again ask for at least what was left, and the stub runs the
same TLBIs for raw data-page words as for the words their read-back gives. For every operation
`op` and old slots: `Tlb.ofWords` of the words `Tlb.words op` writes covers every page `op` covers
and removes everything `op` removes (exactly `op` when its page list has 1 to 32 pages; an empty
list reads back as no operation), and `Tlb.words` of it is `Tlb.words op`. For every raw words `r`,
`Lwk_resume` (`Stub.resume`) issues `Stub.entry` of `Tlb.words (Tlb.ofWords r)`. So orders left
unrun and merged back (`Tlb.merge` only widens, `merge_widens`) are never narrowed. -/
theorem words_round_trip :
    (∀ (op : TlbOp) (old : List Word),
      (∀ va, op.Covers va → (Tlb.ofWords ((Tlb.words op).raw old)).Covers va) ∧
      (∀ asid c, (Tlb.ofWords ((Tlb.words op).raw old)).Removed asid c → op.Removed asid c) ∧
      Tlb.words (Tlb.ofWords ((Tlb.words op).raw old)) = Tlb.words op ∧
      ((∀ p, op = .pages p → p.length ≤ Tlb.MAX_PAGES) → op ≠ .pages [] →
        Tlb.ofWords ((Tlb.words op).raw old) = op)) ∧
    ∀ (r : Tlb.Raw) (asid : Word),
      Stub.resume r asid = Stub.entry (Tlb.words (Tlb.ofWords r)) asid := by
  refine ⟨fun op old => ?_, fun r asid => ?_⟩
  · rw [ofWords_words]
    cases op with
    | none => exact ⟨fun _ h => h, fun _ _ h => h, rfl, fun _ _ => rfl⟩
    | vm => exact ⟨fun _ h => h, fun _ _ h => h, rfl, fun _ _ => rfl⟩
    | asid => exact ⟨fun _ h => h, fun _ _ h => h, rfl, fun _ _ => rfl⟩
    | pages p =>
      simp only []
      by_cases hp : Tlb.MAX_PAGES < p.length
      · rw [ite_eq_left hp]
        refine ⟨fun _ _ => trivial, fun _ _ h => TlbOp.removed_of_noAsid (by simp) h,
          (ite_eq_left hp).symm, fun hle _ => absurd (hle p rfl) (by omega)⟩
      · rw [ite_eq_right hp]
        by_cases h0 : p = []
        · subst h0
          refine ⟨fun _ h => by simp [TlbOp.Covers] at h, fun _ _ _ v hv => by simp at hv, rfl,
            fun _ h => absurd rfl h⟩
        · rw [ite_eq_right h0]
          exact ⟨fun _ h => h, fun _ _ h => h, rfl, fun _ _ => rfl⟩
  · unfold Stub.resume Tlb.ofWords
    by_cases hv : r.vm ≠ 0
    · rw [ite_eq_left hv, ite_eq_left hv]
      rfl
    · rw [ite_eq_right hv, ite_eq_right hv]
      by_cases ha : r.asid ≠ 0 ∨ Tlb.MAX_PAGES < r.count.toNat
      · rw [ite_eq_left ha, ite_eq_left ha]
        rfl
      · rw [ite_eq_right ha, ite_eq_right ha]
        have hle : r.count.toNat ≤ Tlb.MAX_PAGES := by omega
        by_cases h0 : r.count = 0
        · rw [ite_eq_left h0, h0]
          rfl
        · rw [ite_eq_right h0]
          have hlen : (r.slots.take r.count.toNat).length ≤ Tlb.MAX_PAGES := by
            rw [List.length_take]; omega
          have hw : Tlb.words (.pages (r.slots.take r.count.toNat)) =
              ⟨false, false, r.slots.take r.count.toNat⟩ := ite_eq_right (by omega)
          rw [hw]
          unfold Stub.entry
          simp only [Bool.false_eq_true, ite_false, Bool.false_or, decide_eq_true_eq]
          rw [ite_eq_right (by omega)]

namespace StoresExample

open Shadow

/-- A memory of 64 KiB whose kernel tables (root at 0) map 0x40_0000 and 0x60_0000 through one
leaf table at 0x3000, and 0x4000_0000 through the tables at 0x5000 and 0x6000. -/
def word (a : Word) : Word :=
  if a = 0 then 0x401 else if a = 0x1000 then 0x801 else if a = 0x1008 then 0x1401
  else if a = 0x2010 then 0xc01 else if a = 0x2018 then 0xc01 else if a = 0x3000 then 0x1cd7
  else if a = 0x5000 then 0x1801 else if a = 0x6000 then 0x1cd7 else 0

def mem : Word → Option Word := memOf 0x10000 word

def fill' (s : State) (v : Word) : State := (fill mem 0x10000 0 v .read s).1

theorem inv_fill' {s : State} (h : Inv 0x10000 s) (v : Word) : Inv 0x10000 (fill' s v) :=
  (inv_fill mem 0 v .read h (Prod.eta _).symm).1

/-- The first fill of 0x40_0000 into a new four-page shadow makes all three tables. -/
def op : Op := .fill mem 0 0x40_0000 .read

def s0 : State := Shadow.new 4 0x4000_0000

/-- `stores_apply` on that fill: its stores give its pool. -/
example : (s0.apply (op.stores 0x10000 s0)).SamePool (op.run 0x10000 s0) :=
  stores_apply inv_new_four op

/-- After 513 stores the fill has zeroed page 1 and linked it from the root; pages 2 and 3 are
not linked yet. -/
example : (s0.apply ((op.stores 0x10000 s0).take 513)).load 0 0 =
      Fence.poolTableDesc 0x4000_0000 1 ∧
    (s0.apply ((op.stores 0x10000 s0).take 513)).load 1 0 = 0 := by
  native_decide

/-- In `Op.acts` the barrier comes between page 1's zeros and the store that links it. -/
example : (op.acts 0x10000 s0)[512]? = some .dsb ∧
    (op.acts 0x10000 s0)[513]? = some (.store ⟨0, 0, Fence.poolTableDesc 0x4000_0000 1⟩) := by
  native_decide

theorem op_ok : op.Ok s0 := by
  show s0.wouldRelevel 0x40_0000 = false
  native_decide

theorem op_keeps : op.KeepsTree s0 := by
  show s0.fits (s0.missing 0x40_0000) = true
  native_decide

/-- `ring_fill_walks` at that prefix: a walk from the root that ends in a leaf ends in the leaf the
shadow has before the fill or after it. -/
example {va : Word} (hva : Hw.inRange va = true) {k' : Nat} {t' d : Word}
    (hw : Hw.Walks (s0.apply ((op.stores 0x10000 s0).take 513)).image va 0 0x4000_0000 k' t')
    (hr : Hw.read (s0.apply ((op.stores 0x10000 s0).take 513)).image va k' t' = some d)
    (hl : Hw.isLeaf k' d = true) :
    s0.leafOf (untag va) = some d ∨ (op.run 0x10000 s0).leafOf (untag va) = some d :=
  (ring_fill_walks inv_new_four op_ok 513).2 op_keeps hva (Nat.zero_le _) rfl (by decide) hw hr
    hl

/-- A re-level like the traces' one: a five-page shadow, fills of 0x40_0000 and 0x60_0000, a clear
of everything, a fill of 0x40_0000 again. A fill of 0x4000_0000 then needs a table of a level with
no free page while another level still has one. -/
def before : State :=
  fill' (clearAll (fill' (fill' (Shadow.new 5 0x4000_0000) 0x40_0000) 0x60_0000)).1 0x40_0000

theorem inv5 : Inv 0x10000 (Shadow.new 5 0x4000_0000) :=
  (inv_new 0x10000 0x4000_0000 5 (Array.replicate 5 (Array.replicate 512 0)) (by decide)
    (Array.size_replicate ..)
    (fun q hq => by rw [(Array.mem_replicate.mp hq).2, Array.size_replicate]; rfl)
    (by decide) (by decide)).2

theorem invBefore : Inv 0x10000 before :=
  inv_fill' (inv_clearAll (inv_fill' (inv_fill' inv5 _) _) (Prod.eta _).symm).1 _

/-- `would_relevel` says the fill of 0x4000_0000 re-levels, and the fill does, and maps nothing. -/
example : before.wouldRelevel 0x4000_0000 = true ∧
    (fill mem 0x10000 0 0x4000_0000 .read before).2 = .relevelled ∧
    (fill' before 0x4000_0000).relevelled = true ∧
    (fill' before 0x4000_0000).leafOf 0x4000_0000 = none := by
  native_decide

/-- `would_relevel_exact` on it: `leafTable` stops with the re-levelled pool. -/
example : leafTable before 0x4000_0000 = (before.dropForRoom.relevel, .relevelled) := by
  have hw : before.wouldRelevel 0x4000_0000 = true := by native_decide
  rw [(would_relevel_exact invBefore.1.shape 0x4000_0000).2, hw]
  rfl

/-- `fill_relevels` on it: it makes 512 stores, all of zeros, and after them every pool word is what
it was or 0. -/
example : (fillStores mem 0x10000 0 0x4000_0000 .read before).length = 512 ∧
    (∀ st ∈ fillStores mem 0x10000 0 0x4000_0000 .read before, st.value = 0) ∧
    Zeroed (fill' before 0x4000_0000) before :=
  have h := fill_relevels invBefore mem 0 0x4000_0000 .read (by native_decide)
  ⟨by native_decide, h.2.2.2.1, h.2.2.2.2.1⟩

/-- `fill_keeps_levels` on the fill before it, which takes three pages back from their free lists
without a re-level. -/
example : ∀ p k,
    (clearAll (fill' (fill' (Shadow.new 5 0x4000_0000) 0x40_0000) 0x60_0000)).1.HasLevel p k →
      (fill' (clearAll (fill' (fill' (Shadow.new 5 0x4000_0000) 0x40_0000) 0x60_0000)).1
        0x40_0000).HasLevel p k :=
  (fill_keeps_levels (inv_clearAll (inv_fill' (inv_fill' inv5 _) _) (Prod.eta _).symm).1 mem 0
    0x40_0000 .read (by native_decide)).1

/-- `words_round_trip`: 33 pages, too many for the stub's list, read back as an operation that still
covers one of them; two pages read back as they were, over old slots; and for raw words with a count
above 32 the stub runs what their read-back asks for, a flush by ASID. -/
example :
    (Tlb.ofWords ((Tlb.words (.pages ((List.range 33).map (BitVec.ofNat 64 <| · * 4096)))).raw
      [])).Covers 0x5123 ∧
    Tlb.ofWords ((Tlb.words (.pages [0x1000, 0x5000])).raw [7, 7, 7]) = .pages [0x1000, 0x5000] ∧
    Stub.resume ⟨0, 0, 33, []⟩ 1 = [.aside1is 1] :=
  ⟨(words_round_trip.1 _ []).1 _ (show TlbOp.Covers (.pages _) _ by unfold TlbOp.Covers; decide),
    (words_round_trip.1 _ _).2.2.2 (fun p h => by cases h; decide) (by simp),
    (words_round_trip.2 _ _).trans (by decide)⟩

end StoresExample

end Wall
