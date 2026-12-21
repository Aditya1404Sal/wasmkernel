-- SPDX-License-Identifier: MIT
-- Copyright (C) 2026 unkernel contributors

import Wall.RingSys

/-!
What every state of the two-vCPU model (`Wall/RingSys.lean`) keeps, and the proof that every step
keeps it.

The cache must stay right not only for the pool as it is but for every pool image a walk may
still read (`seen`): the images a host operation leaves while the ring vCPU spins, and, in exit
mode, the ones the CPU may read at an entry before the stub's `dsb ishst`. Each image is described
by a shadow state it looks like to a walk (`Shadow.Inert`): every word of a page with a level reads
as that state's word or as an invalid one. The images between two host barriers belong to one run,
and the states of one run have the same levels and the same words above the last level; across a
barrier they only grow. A walk entry the CPU caches from one image links a page of its run's state;
the barrier floor of `SeenFill` drops the older runs, in which that page may not yet be zeroed.

`RGood` is the invariant. Its parts beyond `RSys.Good`:

- EL0 runs, on either vCPU, only with nothing owed: no pending operation, no shadow flag, no
  published orders unrun, and `seen` holding only the current image.
- Each leaf entry EL0 could use agrees with the shadow or the operation now owed removes it
  (`State.toPublish`: the published orders, read back with `Tlb.ofWords`, merged with what is
  pending), and is not global unless a flush of the VM is owed.
- Unless a flush of the VM is owed, the images of `seen` form runs (`Chain`) whose states have
  levels of the shadow's, and, unless the owed operation flushes the ASID, tables of the shadow's
  and leaves that are the shadow's or that the owed operation removes; every walk entry EL0 could
  use links a page of each run's state with its level, and, unless the ASID is flushed, the table
  of its walk.
- Every leaf of the shadow came from a fill, with no flush or switch of its page since (`Sys.Prov`),
  and every access was legal (`Sys.Legal`).

`RSys.reach_rgood`: every reachable state keeps it. While a flush of the VM is owed, `RGood` says
nothing about the images in `seen` nor the walk entries; `RSys.Based` does, and is what makes walks
harmless then: they meet the pool as it was when the flush became owed, with some words zeroed.
`RSys.own_new`: a CPU's own step, in either mode, adds to the cache only entries of its own ASID and
no global leaf, which `Wall/Smp.lean` needs for the lane. `RSys.owing_step`: with a flush of the VM
owed and both vCPUs stopped, a step that keeps them stopped keeps it owed.
-/

namespace Wall

open Shadow (ROOT ENTRIES PoolView)

namespace Shadow

/-- A walk of a pool that agrees with image `u` where `u` is the pool, from a page with an `L`
level, where `u` is safe to walk under `L`, is a walk of `u`. -/
theorem walks_view_safe {len : Word} {u : State} {L : Nat → Nat → Prop} (hsh : u.Shape)
    (hs : WalkSafe len u L) {pool : Word → Option Word} (hv : PoolView u pool) {va : Word}
    {k : Nat} {t : Word} {k' : Nat} {t' : Word} (hw : Hw.Walks pool va k t k' t') :
    ∀ p, L p (ROOT - k) → k ≤ ROOT → t.toNat = u.poolIpa.toNat + p * 4096 →
      Hw.Walks u.image va k t k' t' := by
  have h3 : ROOT = 3 := rfl
  induction hw with
  | here k t => intro _ _ _ _; exact .here k t
  | down k t td k' t' hr htab _ ih =>
    intro p hp hk ht
    obtain ⟨hpp, -, hwords⟩ := hs p _ hp
    have hri := image_read hsh hpp ht va k
    have hrp : Hw.read pool va k t = some (u.load p (Hw.index va k).toNat) := hv _ _ hri
    rw [hrp] at hr
    have hld := Option.some.inj hr
    obtain ⟨hk3, -⟩ := isTable_spec htab
    have e : ROOT - (ROOT - k) = k := by omega
    obtain ⟨-, c, hc, -, hadd⟩ := (hwords _ (hw_index_lt va k)).1 (by rw [e, hld]; exact htab)
    rw [hld] at hadd
    refine .down k t td k' t' (by rw [hri, hld]) htab (ih c ?_ (by omega) hadd)
    rw [show ROOT - (k + 1) = ROOT - k - 1 by omega]
    exact hc

end Shadow

namespace Img

open Shadow (State Core Inert WalkSafe)
open Sys (Cpu LeafOk WalkOk Placed SeenLeaf SeenWalk)

/-! Fills from an image of the pool. -/

/-- Where a walk of image `u`, which looks like `m` to walks, ends when it starts where walk entries
that link pages of `m` with their levels let it: on a page of `m` with its level, reading `u`'s
word there. -/
theorem img_read_placed (k : Cpu) {len : Word} {u m : State} (hc : Core len m) (hu : u.Shape)
    (hi : Inert u m) (hroot : k.root &&& Hw.ADDR = m.poolIpa) {pool : Word → Option Word}
    (hv : PoolView u pool) {c : Hw.Cache} (hw : ∀ w ∈ c.walks, SeenWalk k w → Placed m w)
    {va : Word} (hva : Hw.inRange va = true) {n : Nat} {t : Word} {n' : Nat} {t' x : Word}
    (hs : Hw.Start c k.root k.asid va n t) (hws : Hw.Walks pool va n t n' t')
    (hrd : Hw.read pool va n' t' = some x) :
    n' ≤ ROOT ∧ ∃ p', m.HasLevel p' (ROOT - n') ∧ p' < u.pages ∧
      t'.toNat = m.poolIpa.toNat + p' * 4096 ∧ u.load p' (Hw.index va n').toNat = x := by
  have hsafe : WalkSafe len u m.HasLevel := hi.walkSafe (fun _ _ h => h) hc.walkSafe
  obtain ⟨hn, p, hp, ht⟩ := Sys.start_placed k hroot hw hva hs
  have ht' : t.toNat = u.poolIpa.toNat + p * 4096 := by rw [hi.1]; exact ht
  have hwu := Shadow.walks_view_safe hu hsafe hv hws p hp hn ht'
  obtain ⟨p', hp', hpp', -, hn', ht2⟩ := Shadow.walks_safe hu hsafe hwu p hp hn ht'
  have hri := Shadow.image_read hu hpp' ht2 va n'
  have hrp : Hw.read pool va n' t' = some (u.load p' (Hw.index va n').toNat) := hv _ _ hri
  rw [hrp] at hrd
  exact ⟨hn', p', hp', hpp', by rw [← hi.1]; exact ht2, Option.some.inj hrd⟩

/-- `Sys.fill_placed` for an image: fills from image `u`, which looks like `m` to walks, add only
walk entries that link pages of `m` with their levels and leaf entries of the CPU's own ASID that
are not global, when every walk entry a walk could start from links such a page. -/
theorem img_fill_placed (k : Cpu) {len : Word} {u m : State} (hc : Core len m) (hu : u.Shape)
    (hi : Inert u m) (hroot : k.root &&& Hw.ADDR = m.poolIpa) {pool : Word → Option Word}
    (hv : PoolView u pool) {c c' : Hw.Cache} (hf : Hw.Fill c pool k.root k.asid c')
    (hw : ∀ w ∈ c.walks, SeenWalk k w → Placed m w) :
    (∀ w ∈ c'.walks, SeenWalk k w → Placed m w) ∧
    (∀ e ∈ c'.leaves, e ∈ c.leaves ∨ (e.asid = k.asid ∧ Hw.global e.desc = false)) := by
  have h3 : ROOT = 3 := rfl
  have hsafe : WalkSafe len u m.HasLevel := hi.walkSafe (fun _ _ h => h) hc.walkSafe
  induction hf with
  | refl => exact ⟨hw, fun e he => Or.inl he⟩
  | leaf c₁ va n t n' t' d vpn _ hr hs hws hrd hlf _ ih =>
    obtain ⟨ihw, ihl⟩ := ih
    refine ⟨ihw, fun e he => ?_⟩
    rcases List.mem_cons.mp he with rfl | he
    · right
      obtain ⟨hn', p', hp', -, -, hld⟩ := img_read_placed k hc hu hi hroot hv ihw hr hs hws hrd
      obtain ⟨-, -, hwords⟩ := hsafe p' _ hp'
      have e : ROOT - (ROOT - n') = n' := by omega
      obtain ⟨-, hg, -⟩ := (hwords _ (Shadow.hw_index_lt va n')).2 (by rw [e, hld]; exact hlf)
      rw [hld] at hg
      exact ⟨rfl, hg⟩
    · exact ihl e he
  | table c₁ va n t n' t' td _ hr hs hws hrd htb ih =>
    obtain ⟨ihw, ihl⟩ := ih
    refine ⟨fun w hw' hsw => ?_, ihl⟩
    rcases List.mem_cons.mp hw' with rfl | hw'
    · obtain ⟨hn', p', hp', -, -, hld⟩ := img_read_placed k hc hu hi hroot hv ihw hr hs hws hrd
      obtain ⟨hk3, -⟩ := Shadow.isTable_spec htb
      obtain ⟨-, -, hwords⟩ := hsafe p' _ hp'
      have e : ROOT - (ROOT - n') = n' := by omega
      obtain ⟨-, c2, hcl, -, hadd⟩ :=
        (hwords _ (Shadow.hw_index_lt va n')).1 (by rw [e, hld]; exact htb)
      rw [hld] at hadd
      refine ⟨show n' + 1 ≤ ROOT by omega, c2, (?_ : m.HasLevel c2 (ROOT - (n' + 1))),
        by rw [hadd, hi.1]⟩
      rw [show ROOT - (n' + 1) = ROOT - n' - 1 by omega]
      exact hcl
    · exact ihw w hw' hsw

/-- What the stub's run over image `u`, which looks like `m` to walks, adds to the cache: entries of
the CPU's own ASID and no global leaf entry, when every walk entry the CPU could start from links a
page of `m` with its level. -/
theorem stub_own (k : Cpu) {len : Word} {u m : State} (hc : Core len m) (hu : u.Shape)
    (hi : Inert u m) (hroot : k.root &&& Hw.ADDR = m.poolIpa) {ops : List Tlbi} {c c' : Hw.Cache}
    (hrun : Sys.StubRun k u ops c c') :
    (∀ w ∈ c.walks, SeenWalk k w → Placed m w) →
    (∀ e ∈ c'.leaves, e ∈ c.leaves ∨ (e.asid = k.asid ∧ Hw.global e.desc = false)) ∧
    (∀ w ∈ c'.walks, w ∈ c.walks ∨ w.asid = k.asid) := by
  induction hrun with
  | nil pool hv hf =>
    exact fun hw => ⟨(img_fill_placed k hc hu hi hroot hv hf hw).2, Sys.fill_walks_own hf⟩
  | @cons op ops c c₁ c' pool hv hf _ ih =>
    intro hw
    obtain ⟨hp₁, hl₁⟩ := img_fill_placed k hc hu hi hroot hv hf hw
    have hw₁ := Sys.fill_walks_own hf
    obtain ⟨hl₂, hw₂⟩ := ih fun w hw' hs => hp₁ w ((Hw.apply_sub op c₁).2 w hw') hs
    refine ⟨fun e he => ?_, fun w hw' => ?_⟩
    · rcases hl₂ e he with h | h
      · exact hl₁ e ((Hw.apply_sub op c₁).1 e h)
      · exact Or.inr h
    · rcases hw₂ w hw' with h | h
      · exact hw₁ w ((Hw.apply_sub op c₁).2 w h)
      · exact Or.inr h

/-- Where a walk of image `u`, which looks like `m` to walks, ends when it starts where walk entries
that agree with `m` let it: on the table of `m`'s walk, and a valid word it reads there is `m`'s. -/
theorem img_read (k : Cpu) {len : Word} {u m : State} (hc : Core len m) (hu : u.Shape)
    (hi : Inert u m) (hroot : k.root &&& Hw.ADDR = m.poolIpa) {pool : Word → Option Word}
    (hv : PoolView u pool) {c : Hw.Cache} (hw : ∀ w ∈ c.walks, SeenWalk k w → WalkOk m w)
    {va : Word} (hva : Hw.inRange va = true) {n : Nat} {t : Word} {n' : Nat} {t' x : Word}
    (hs : Hw.Start c k.root k.asid va n t) (hws : Hw.Walks pool va n t n' t')
    (hrd : Hw.read pool va n' t' = some x) (hx : x &&& 1 ≠ 0) :
    n' ≤ ROOT ∧ ∃ p', m.tableAt (untag va) n' = some p' ∧
      t'.toNat = m.poolIpa.toNat + p' * 4096 ∧ Hw.read m.image va n' t' = some x ∧
      m.load p' (Hw.index va n').toNat = x := by
  have hsafe : WalkSafe len u m.HasLevel := hi.walkSafe (fun _ _ h => h) hc.walkSafe
  obtain ⟨hn, p, hp, ht⟩ := Sys.start_ok k hroot hw hva hs
  have hlp := Shadow.State.tableAt_live hc (untag va) n p hn hp
  have ht' : t.toNat = u.poolIpa.toNat + p * 4096 := by rw [hi.1]; exact ht
  have hwu := Shadow.walks_view_safe hu hsafe hv hws p hlp.hasLevel hn ht'
  have hwm := hi.walks hu hc hwu p hn hp ht
  obtain ⟨hn', p', hp', ht2⟩ := Shadow.walk_follows hc hwm p hn hp ht
  have hlp' := Shadow.State.tableAt_live hc (untag va) n' p' hn' hp'
  have hpp := Shadow.live_lt_pages hc hlp'
  have hri := Shadow.image_read hu (by rw [hi.2.1]; exact hpp) (by rw [hi.1]; exact ht2) va n'
  have hrp : Hw.read pool va n' t' = some (u.load p' (Hw.index va n').toNat) := hv _ _ hri
  rw [hrp] at hrd
  have hld := Option.some.inj hrd
  have heq : m.load p' (Hw.index va n').toNat = x := by
    rcases hi.2.2 p' _ hlp'.hasLevel (Hw.index va n').toNat with e | e
    · rw [← e, hld]
    · exact absurd (hld ▸ e) hx
  exact ⟨hn', p', hp', ht2, by rw [Shadow.image_read hc.shape hpp ht2, heq], heq⟩

/-- `Sys.fill_ok` for an image: fills from image `u`, which looks like `m` to walks, add only walk
entries that agree with `m` and leaf entries for `m`'s own leaves that are not global, when every
walk entry a walk could start from agrees with `m`. -/
theorem img_fill_ok (k : Cpu) {len : Word} {u m : State} (hc : Core len m) (hu : u.Shape)
    (hi : Inert u m) (hroot : k.root &&& Hw.ADDR = m.poolIpa) {pool : Word → Option Word}
    (hv : PoolView u pool) {c c' : Hw.Cache} (hf : Hw.Fill c pool k.root k.asid c')
    (hw : ∀ w ∈ c.walks, SeenWalk k w → WalkOk m w) :
    (∀ w ∈ c'.walks, SeenWalk k w → WalkOk m w) ∧
    (∀ e ∈ c'.leaves, SeenLeaf k e → e ∈ c.leaves ∨ (LeafOk m e ∧ Hw.global e.desc = false)) := by
  have h3 : ROOT = 3 := rfl
  induction hf with
  | refl => exact ⟨hw, fun e he _ => Or.inl he⟩
  | leaf c₁ va n t n' t' d vpn _ hr hs hws hrd hlf hspan ih =>
    obtain ⟨ihw, ihl⟩ := ih
    refine ⟨ihw, fun e he hse => ?_⟩
    rcases List.mem_cons.mp he with rfl | he
    · right
      obtain ⟨hn', p', hp', ht', hri, -⟩ :=
        img_read k hc hu hi hroot hv ihw hr hs hws hrd (Shadow.bit0_of_isLeaf hlf)
      obtain ⟨rfl, hty, hct, hg, hleaf⟩ := Shadow.walk_leaf hc hr hn' hp' ht' hri hlf
      have hs0 : Hw.span 3 d = 0 := by simp [Hw.span, hct]
      have hvpn : vpn = Hw.page va := by simpa [hs0] using hspan
      refine ⟨fun va2 hr2 hp2 => ?_, hg⟩
      show m.leafOf (untag va2) = some (Hw.asPage 3 d vpn)
      rw [Hw.asPage_page d vpn hty hct, Shadow.leafOf_page m (hp2.trans hvpn) hr hr2]
      exact hleaf
    · exact ihl e he hse
  | table c₁ va n t n' t' td _ hr hs hws hrd htb ih =>
    obtain ⟨ihw, ihl⟩ := ih
    refine ⟨fun w hw' hsw => ?_, ihl⟩
    rcases List.mem_cons.mp hw' with rfl | hw'
    · obtain ⟨hn', p', hp', -, -, hld⟩ :=
        img_read k hc hu hi hroot hv ihw hr hs hws hrd (Shadow.bit0_of_isTable htb)
      obtain ⟨hk3, hty⟩ := Shadow.isTable_spec htb
      have hlp' := Shadow.State.tableAt_live hc (untag va) n' p' hn' hp'
      obtain ⟨-, htw, -⟩ := core_hw_words hc hlp'.hasLevel (Shadow.hw_index_lt va n')
      have e : ROOT - (ROOT - n') = n' := by omega
      obtain ⟨-, c2, hcl, hc0, hcp, hadd⟩ := htw (by rw [e, hld]; exact htb)
      rw [hld] at hadd
      have hnext : m.tableAt (untag va) (n' + 1) = some c2 := by
        rw [Shadow.State.tableAt_succ, hp', Option.bind_some,
          Shadow.index_untag va (n := n') (by omega), hld]
        exact Shadow.child_of_addr hc.shape hty hadd hc0 hcp
      refine ⟨⟨show n' + 1 ≤ ROOT by omega, c2, (?_ : m.HasLevel c2 (ROOT - (n' + 1))), hadd⟩,
        fun va2 _ hpre => ?_⟩
      · rw [show ROOT - (n' + 1) = ROOT - n' - 1 by omega]
        exact hcl
      · refine ⟨c2, ?_, hadd⟩
        show m.tableAt (untag va2) (n' + 1) = some c2
        rw [Shadow.tableAt_prefix m (n := n') (by omega) hpre]
        exact hnext
    · exact ihw w hw' hsw

/-! Runs of images. -/

/-- Every page with a level in `M` has it in `M'`. -/
def Lev (M M' : State) : Prop := ∀ p l, M.HasLevel p l → M'.HasLevel p l

/-- Every table of `M`'s walks is the same table of `M'`'s. -/
def Tab (M M' : State) : Prop :=
  ∀ va n p, n ≤ ROOT → M.tableAt va n = some p → M'.tableAt va n = some p

/-- `M'` has `M`'s levels, and, when `keep`, `M`'s tables. -/
def Grows (keep : Prop) (M M' : State) : Prop := Lev M M' ∧ (keep → Tab M M')

theorem Lev.refl (M : State) : Lev M M := fun _ _ h => h

theorem Lev.trans {a b c : State} (h₁ : Lev a b) (h₂ : Lev b c) : Lev a c :=
  fun p l h => h₂ p l (h₁ p l h)

theorem Tab.refl (M : State) : Tab M M := fun _ _ _ _ h => h

theorem Tab.trans {a b c : State} (h₁ : Tab a b) (h₂ : Tab b c) : Tab a c :=
  fun va n p hn h => h₂ va n p hn (h₁ va n p hn h)

theorem Grows.refl (keep : Prop) (M : State) : Grows keep M M := ⟨Lev.refl M, fun _ => Tab.refl M⟩

theorem Grows.trans {keep : Prop} {a b c : State} (h₁ : Grows keep a b) (h₂ : Grows keep b c) :
    Grows keep a c :=
  ⟨h₁.1.trans h₂.1, fun h => (h₁.2 h).trans (h₂.2 h)⟩

theorem Grows.weaken {keep keep' : Prop} {a b : State} (h : Grows keep a b) (hk : keep' → keep) :
    Grows keep' a b :=
  ⟨h.1, fun h' => h.2 (hk h')⟩

/-- `m` has `M`'s place, levels and words above the last level. -/
def Same (m M : State) : Prop :=
  m.poolIpa = M.poolIpa ∧ m.pages = M.pages ∧ (∀ p l, m.HasLevel p l ↔ M.HasLevel p l) ∧
    ∀ p l, M.HasLevel p l → 0 < l → ∀ i, m.load p i = M.load p i

theorem Same.refl (M : State) : Same M M := ⟨rfl, rfl, fun _ _ => Iff.rfl, fun _ _ _ _ _ => rfl⟩

/-- States with the same words above the last level have the same tables. -/
theorem Same.tableAt {len : Word} {m M : State} (hM : Core len M) (h : Same m M) (va : Word) :
    ∀ n, n ≤ ROOT → m.tableAt va n = M.tableAt va n :=
  Shadow.tableAt_eq_of_tables hM h.1 h.2.1
    (fun p k j hp hk => h.2.2.2 p k hp.hasLevel hk j) va

theorem Same.placed {m M : State} (h : Same m M) (w : Hw.WalkEntry) :
    Placed m w ↔ Placed M w := by
  unfold Placed
  rw [h.1]
  constructor
  · rintro ⟨h1, p, hp, ht⟩
    exact ⟨h1, p, (h.2.2.1 p _).mp hp, ht⟩
  · rintro ⟨h1, p, hp, ht⟩
    exact ⟨h1, p, (h.2.2.1 p _).mpr hp, ht⟩

theorem Same.walkOk {len : Word} {m M : State} (hM : Core len M) (h : Same m M)
    (w : Hw.WalkEntry) : WalkOk m w ↔ WalkOk M w := by
  unfold WalkOk
  rw [h.placed w, h.1]
  constructor
  · rintro ⟨hp, hall⟩
    refine ⟨hp, fun va hr hpre => ?_⟩
    obtain ⟨q, hq, ht⟩ := hall va hr hpre
    exact ⟨q, by rw [← h.tableAt hM _ _ hp.1]; exact hq, ht⟩
  · rintro ⟨hp, hall⟩
    refine ⟨hp, fun va hr hpre => ?_⟩
    obtain ⟨q, hq, ht⟩ := hall va hr hpre
    exact ⟨q, by rw [h.tableAt hM _ _ hp.1]; exact hq, ht⟩

theorem Lev.placed {M M' : State} (h : Lev M M') (hipa : M'.poolIpa = M.poolIpa)
    {w : Hw.WalkEntry} (hw : Placed M w) : Placed M' w := by
  obtain ⟨h1, p, hp, ht⟩ := hw
  exact ⟨h1, p, h p _ hp, by rw [hipa]; exact ht⟩

theorem Grows.walkOk {M M' : State} (h : Grows True M M') (hipa : M'.poolIpa = M.poolIpa)
    {w : Hw.WalkEntry} (hw : WalkOk M w) : WalkOk M' w := by
  obtain ⟨hp, hall⟩ := hw
  refine ⟨h.1.placed hipa hp, fun va hr hpre => ?_⟩
  obtain ⟨q, hq, ht⟩ := hall va hr hpre
  exact ⟨q, h.2 trivial _ _ _ hp.1 hq, by rw [hipa]; exact ht⟩

/-- The images of a list `seen` (newest first) in runs. `Chain Img Run G M l`: every image of `l`
before its first barrier is `Img`-related to the run's state `M`; past a barrier the run's state
is an older one `M'`, with `Run M'` and `G M' M`. A run may also be split where no barrier is
(`split`), between two states each `G`-related to the other. -/
inductive Chain (Img : State → State → Prop) (Run : State → Prop) (G : State → State → Prop) :
    State → List (Option State) → Prop
  | nil {M : State} : Chain Img Run G M []
  | img {M u : State} {l : List (Option State)} :
      Img M u → Chain Img Run G M l → Chain Img Run G M (some u :: l)
  | bar {M M' : State} {l : List (Option State)} :
      Run M' → G M' M → Chain Img Run G M' l → Chain Img Run G M (none :: l)
  | split {M M' : State} {l : List (Option State)} :
      Run M' → G M' M → G M M' → Chain Img Run G M' l → Chain Img Run G M l

theorem Chain.mono {Img Img' : State → State → Prop} {Run Run' : State → Prop}
    {G G' : State → State → Prop} (hI : ∀ M u, Img M u → Img' M u) (hR : ∀ M, Run M → Run' M)
    (hG : ∀ M M', G M M' → G' M M') {M : State} {l : List (Option State)}
    (h : Chain Img Run G M l) : Chain Img' Run' G' M l := by
  induction h with
  | nil => exact .nil
  | img hu _ ih => exact .img (hI _ _ hu) ih
  | bar hr hg _ ih => exact .bar (hR _ hr) (hG _ _ hg) ih
  | split hr hg hg' _ ih => exact .split (hR _ hr) (hG _ _ hg) (hG _ _ hg') ih

/-- The run of an image keeps no barrier: what is left of `l` before its first barrier stays a
chain, under any `Run'` that the run's states and those `G`-above them keep. -/
theorem Chain.takeWhile {Img : State → State → Prop} {Run Run' : State → Prop}
    {G : State → State → Prop} (htr : ∀ a b c, G a b → G b c → G a c) {M : State}
    {l : List (Option State)} (h : Chain Img Run G M l) :
    (∀ R, Run R → G M R → Run' R) → Chain Img Run' G M (l.takeWhile (·.isSome)) := by
  induction h with
  | nil => intro _; exact .nil
  | img hu _ ih =>
    intro hR
    simp only [List.takeWhile, Option.isSome_some]
    exact .img hu (ih hR)
  | bar _ _ _ _ => intro _; simp only [List.takeWhile, Option.isSome_none]; exact .nil
  | @split M M' l hr hg hg' _ ih =>
    intro hR
    exact .split (hR M' hr hg') hg hg' (ih fun R hR' hG => hR R hR' (htr _ _ _ hg' hG))

/-- The run of image `u` in a chain over `newer ++ some u :: older`: its state `Mi`, related to
`u` and `G`-below the newest state; and the chain the barrier floor of a fill from `u` leaves, under
any `Run'` that the states `G`-above `Mi` keep. -/
theorem Chain.floor {Img : State → State → Prop} {Run : State → Prop} {G : State → State → Prop}
    (hrefl : ∀ a, G a a) (htr : ∀ a b c, G a b → G b c → G a c) {u : State}
    {older : List (Option State)} :
    ∀ {M : State} {L : List (Option State)}, Chain Img Run G M L → Run M →
      ∀ newer, L = newer ++ some u :: older →
      ∃ Mi, Img Mi u ∧ Run Mi ∧ G Mi M ∧
        ∀ Run' : State → Prop, (∀ R, Run R → G Mi R → Run' R) →
          Chain Img Run' G M (newer ++ some u :: older.takeWhile (·.isSome)) := by
  intro M L h
  induction h with
  | nil => intro _ newer hL; cases newer <;> cases hL
  | @img M x l hx hl ih =>
    intro hrun newer hL
    cases newer with
    | nil =>
      simp only [List.nil_append, List.cons.injEq, Option.some.injEq] at hL
      obtain ⟨rfl, rfl⟩ := hL
      refine ⟨M, hx, hrun, hrefl M, fun Run' hR => ?_⟩
      exact .img hx (hl.takeWhile htr fun R hR' hG => hR R hR' hG)
    | cons y newer' =>
      simp only [List.cons_append, List.cons.injEq] at hL
      obtain ⟨rfl, hL⟩ := hL
      obtain ⟨Mi, h1, h2, h3, h4⟩ := ih hrun newer' hL
      exact ⟨Mi, h1, h2, h3, fun Run' hR => .img hx (h4 Run' hR)⟩
  | @bar M M' l hr hg hl ih =>
    intro _ newer hL
    cases newer with
    | nil => cases hL
    | cons y newer' =>
      simp only [List.cons_append, List.cons.injEq] at hL
      obtain ⟨rfl, hL⟩ := hL
      obtain ⟨Mi, h1, h2, h3, h4⟩ := ih hr newer' hL
      exact ⟨Mi, h1, h2, htr _ _ _ h3 hg, fun Run' hR => .bar (hR M' hr h3) hg (h4 Run' hR)⟩
  | @split M M' l hr hg hg' hl ih =>
    intro _ newer hL
    obtain ⟨Mi, h1, h2, h3, h4⟩ := ih hr newer hL
    exact ⟨Mi, h1, h2, htr _ _ _ h3 hg, fun Run' hR => .split (hR M' hr h3) hg hg' (h4 Run' hR)⟩

/-! The runs a host operation adds to `seen`. -/

/-- Every leaf of `m` is one of `s` or of `s'`. -/
def LeavesIn (s s' m : State) : Prop :=
  ∀ va d, m.leafOf va = some d → s.leafOf va = some d ∨ s'.leafOf va = some d

/-- An image during an operation from `s` to `s'`, in a run with state `M`: it looks to walks like
a state with `M`'s levels and words above the last level, whose leaves are `s`'s or `s'`'s when the
operation keeps the tree (`keep`). -/
def OpImg (len : Word) (s s' : State) (keep : Prop) (M u : State) : Prop :=
  u.Shape ∧ ∃ m, Core len m ∧ Inert u m ∧ Same m M ∧ (keep → LeavesIn s s' m)

/-- A run's state during an operation from `s` to `s'`: between the two in levels, and, when the
operation keeps the tree, in tables. -/
def OpRun (len : Word) (s s' : State) (keep : Prop) (M : State) : Prop :=
  Core len M ∧ M.poolIpa = s.poolIpa ∧ M.pages = s.pages ∧ Grows keep s M ∧ Grows keep M s'

/-- The images of an operation's acts from `s` (`Shadow.actImages`), put before a chain whose
newest state is `s`, make a chain whose newest state `M` has `s'`'s levels and, when `keep`,
tables; for any `Img`, `Run` and `G` that the operation's images and states meet. -/
def OpChains (len : Word) (s s' : State) (keep : Prop) (acts : List Shadow.Act) : Prop :=
  ∀ (Img : State → State → Prop) (Run : State → Prop) (G : State → State → Prop),
    (∀ M u, OpImg len s s' keep M u → Img M u) → (∀ M, OpRun len s s' keep M → Run M) →
    (∀ M M', Grows keep M M' → G M M') → ∀ rest, Chain Img Run G s rest →
    ∃ M, Chain Img Run G M ((Shadow.actImages s acts).reverse ++ rest) ∧
      OpRun len s s' keep M ∧ Grows keep s' M

theorem actImages_append : ∀ (l₁ l₂ : List Shadow.Act) (u : State),
    Shadow.actImages u (l₁ ++ l₂) =
      Shadow.actImages u l₁ ++ Shadow.actImages (u.apply (Shadow.Act.stores l₁)) l₂
  | [], _, _ => rfl
  | .store st :: l₁, l₂, u => by
    simp only [List.cons_append, Shadow.actImages, Shadow.Act.stores, actImages_append l₁ l₂,
      Shadow.apply_cons]
  | .dsb :: l₁, l₂, u => by
    simp only [List.cons_append, Shadow.actImages, Shadow.Act.stores, actImages_append l₁ l₂]

/-- The images after each store of `l`, each `Img`-related to `M`, put before a chain of `M`. -/
theorem chain_stores {Img : State → State → Prop} {Run : State → Prop}
    {G : State → State → Prop} {M : State} :
    ∀ (l : List Shadow.Store) (u : State) (rest : List (Option State)),
      (∀ n, 0 < n → n ≤ l.length → Img M (u.apply (l.take n))) →
      Chain Img Run G M rest →
      Chain Img Run G M ((Shadow.actImages u (l.map .store)).reverse ++ rest) := by
  intro l
  induction l with
  | nil => intro _ _ _ h; exact h
  | cons st l ih =>
    intro u rest hall h
    have e : (Shadow.actImages u ((st :: l).map .store)).reverse ++ rest =
        (Shadow.actImages (u.store st.page st.index st.value) (l.map .store)).reverse ++
          (some (u.store st.page st.index st.value) :: rest) := by
      simp [Shadow.actImages]
    rw [e]
    have h1 := hall 1 (by omega) (by simp)
    simp only [List.take_succ_cons, List.take_zero, Shadow.apply_cons, Shadow.apply_nil] at h1
    refine ih _ _ (fun n hn hle => ?_) (.img h1 h)
    have := hall (n + 1) (by omega) (by simp; omega)
    rwa [List.take_succ_cons, Shadow.apply_cons] at this

/-- Images of stores of invalid words from `u`, which has `t`'s pool, each look like `t`. -/
theorem chain_zeros {len : Word} {s s' : State} {keep : Prop} {Img : State → State → Prop}
    {Run : State → Prop} {G : State → State → Prop}
    (hI : ∀ M u, OpImg len s s' keep M u → Img M u) {t u : State} (ht : Core len t)
    (hu : u.Shape) (hut : u.SamePool t) (hkt : keep → LeavesIn s s' t) (l : List Shadow.Store)
    (hz : ∀ st ∈ l, st.value &&& 1 = 0) {rest : List (Option State)}
    (h : Chain Img Run G t rest) :
    Chain Img Run G t ((Shadow.actImages u (l.map .store)).reverse ++ rest) :=
  chain_stores l u rest (fun _ _ _ => hI t _ ⟨Shadow.apply_shape hu _, t, ht,
    Shadow.Inert.same (Shadow.SamePool.apply hu ht.shape hut _)
      (Shadow.inert_of_zeros ht.shape fun st h => hz st (List.mem_of_mem_take h)),
    Same.refl t, hkt⟩) h

theorem zero_bit {l : List Shadow.Store} (h : ∀ st ∈ l, st.value = 0) :
    ∀ st ∈ l, st.value &&& 1 = 0 := fun st hs => by rw [h st hs]; rfl

/-- The descent's images: for each table it makes, the new page's zeros (looking like the state
before), the barrier, then the link and what follows (looking like the state after the link). -/
theorem descend_chain {len : Word} {s s' : State} {keep : Prop} {Img : State → State → Prop}
    {Run : State → Prop} {G : State → State → Prop}
    (hI : ∀ M u, OpImg len s s' keep M u → Img M u) (hR : ∀ M, OpRun len s s' keep M → Run M)
    (hG : ∀ M M', Grows keep M M' → G M M') (va : Word) :
    ∀ (l : Nat) (t : State) (page : Nat) (u : State) (rest : List (Option State)),
      l ≤ ROOT → Core len t → t.tableAt va (ROOT - l) = some page → u.Shape → u.SamePool t →
      t.poolIpa = s.poolIpa → t.pages = s.pages → Grows keep s t → (keep → LeavesIn s s' t) →
      Grows keep (Shadow.leafTable.descend va t l page).1 s' → Chain Img Run G t rest →
      Chain Img Run G (Shadow.leafTable.descend va t l page).1
        ((Shadow.actImages u (Shadow.descendActs va t l page)).reverse ++ rest) := by
  intro l
  induction l with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ h; exact h
  | succ l ih =>
    intro t page u rest hl hc hp hu hut hipa hpages hst hkt hend h
    have htab : ∀ c, t.child (t.load page (Lane.index va (l + 1)).toNat) = some c →
        t.tableAt va (ROOT - l) = some c := by
      intro c h2
      have e : ROOT - l = ROOT - (l + 1) + 1 := by omega
      rw [e, Shadow.State.tableAt_succ, hp, Option.bind_some,
        show ROOT - (ROOT - (l + 1)) = l + 1 by omega]
      exact h2
    have hspec := Shadow.descend_spec (len := len) va (l + 1) t page hl hc hp
    have htend : Grows keep t (Shadow.leafTable.descend va t (l + 1) page).1 :=
      ⟨hspec.2.2.2.2.1, fun _ => hspec.2.1.1⟩
    have hrt : Run t := hR t ⟨hc, hipa, hpages, hst, htend.trans hend⟩
    cases hch : t.child (t.load page (Lane.index va (l + 1)).toNat) with
    | some c =>
      have e1 : Shadow.descendActs va t (l + 1) page = Shadow.descendActs va t l c := by
        simp only [Shadow.descendActs, hch]
      have e2 : Shadow.leafTable.descend va t (l + 1) page = Shadow.leafTable.descend va t l c := by
        simp only [Shadow.leafTable.descend, hch]
      rw [e1, e2]
      rw [e2] at hend
      exact ih t c u rest (by omega) hc (htab c hch) hu hut hipa hpages hst hkt hend h
    | none =>
      cases ha : t.alloc l with
      | mk s1 r1 =>
        cases r1 with
        | none =>
          have hs1 : s1 = t := (Shadow.State.alloc_none ha).1
          have e1 : Shadow.descendActs va t (l + 1) page = [] := by
            simp only [Shadow.descendActs, hch, ha]
          have e2 : (Shadow.leafTable.descend va t (l + 1) page).1 = t := by
            simp only [Shadow.leafTable.descend, hch, ha]
            exact hs1
          rw [e1, e2]
          exact h
        | some c =>
          obtain ⟨hc2, hk, -, -, hlev, hipa1, hpages1, -, -, -, htab2, -, -, -⟩ :=
            Shadow.descend_step hl hc hp hch ha
          have hnn := Shadow.descend_step_noNew hl hc hp ha
          have e1 : Shadow.descendActs va t (l + 1) page =
              (Shadow.zeroStores c).map .store ++ .dsb ::
                .store ⟨page, (Lane.index va (l + 1)).toNat, Fence.poolTableDesc s1.poolIpa c⟩ ::
                Shadow.descendActs va (s1.store page (Lane.index va (l + 1)).toNat
                  (Fence.poolTableDesc s1.poolIpa c)) l c := by
            simp only [Shadow.descendActs, hch, ha]
          have e2 : Shadow.leafTable.descend va t (l + 1) page =
              Shadow.leafTable.descend va (s1.store page (Lane.index va (l + 1)).toNat
                (Fence.poolTableDesc s1.poolIpa c)) l c := by
            simp only [Shadow.leafTable.descend, hch, ha]
          generalize ht' : s1.store page (Lane.index va (l + 1)).toNat
            (Fence.poolTableDesc s1.poolIpa c) = t' at hc2 hk hnn htab2 e1 e2
          have hsh1 := (Shadow.alloc_effect hc.shape ha).2.1
          have hu0 : (u.apply (Shadow.zeroStores c)).SamePool s1 :=
            Shadow.SamePool.trans (Shadow.SamePool.apply hu hc.shape hut _)
              (Shadow.alloc_same hc.shape ha)
          have hus0 := Shadow.apply_shape hu (Shadow.zeroStores c)
          have huL : ((u.apply (Shadow.zeroStores c)).store page (Lane.index va (l + 1)).toNat
              (Fence.poolTableDesc s1.poolIpa c)).SamePool t' := by
            rw [← ht']
            exact Shadow.SamePool.store hus0 hsh1 hu0 _ _ _
          generalize huLd : (u.apply (Shadow.zeroStores c)).store page (Lane.index va (l + 1)).toNat
            (Fence.poolTableDesc s1.poolIpa c) = uL at huL
          have huLs : uL.Shape := by rw [← huLd]; exact Shadow.State.store_shape hus0 _ _ _
          have e3 : (Shadow.actImages u (Shadow.descendActs va t (l + 1) page)).reverse ++ rest =
              (Shadow.actImages uL (Shadow.descendActs va t' l c)).reverse ++
                (some uL :: none ::
                  ((Shadow.actImages u ((Shadow.zeroStores c).map .store)).reverse ++ rest)) := by
            rw [e1, actImages_append, Shadow.Act.stores_map, ← huLd]
            simp [Shadow.actImages]
          rw [e3, e2]
          rw [e2] at hend
          have hlev' : Lev t t' := by rw [← ht']; exact hlev
          have hgt : Grows keep t t' := ⟨hlev', fun _ => hk.1⟩
          have hkt' : keep → LeavesIn s s' t' := fun hkp va' d hd => hkt hkp va' d (hnn va' d hd)
          have h1 := chain_zeros hI hc hu hut hkt (Shadow.zeroStores c)
            (zero_bit fun st hs => by
              simp only [Shadow.zeroStores, List.mem_map] at hs
              obtain ⟨_, _, rfl⟩ := hs
              rfl) h
          have h3 : Chain Img Run G t' (some uL :: none ::
              ((Shadow.actImages u ((Shadow.zeroStores c).map .store)).reverse ++ rest)) :=
            .img (hI t' uL ⟨huLs, t', hc2, Shadow.Inert.same huL (Shadow.Inert.refl t'),
              Same.refl t', hkt'⟩) (.bar hrt (hG t t' hgt) h1)
          have hipa' : t'.poolIpa = s.poolIpa := by rw [← ht', ← hipa]; exact hipa1
          have hpages' : t'.pages = s.pages := by rw [← ht', ← hpages]; exact hpages1
          exact ih t' c uL _ (by omega) hc2 htab2 huLs huL hipa' hpages' (hst.trans hgt) hkt'
            hend h3

/-- `fill` and its acts, unfolded as `Shadow.fill_cases` unfolds its stores. -/
theorem fill_acts_cases (mem : Word → Option Word) (len pgd va : Word) (a : Access) (s : State) :
    ((Shadow.fill mem len pgd va a s).1 = s ∧ Shadow.fillActs mem len pgd va a s = []) ∨
    (s.relevels va = true ∧
      Shadow.fill mem len pgd va a s = (s.dropForRoom.relevel, .relevelled) ∧
      Shadow.fillActs mem len pgd va a s = (Shadow.preStores s va).map .store) ∨
    s.relevels va = false ∧
    ∃ table want t r, Shadow.leafTable.descend va (Shadow.midOf s va) ROOT 0 = (t, r) ∧
      ((r = none ∧ (Shadow.fill mem len pgd va a s).1 = t ∧
          Shadow.fillActs mem len pgd va a s =
            (Shadow.preStores s va).map .store ++
              Shadow.descendActs va (Shadow.midOf s va) ROOT 0 ++
              []) ∨
       ∃ page, r = some page ∧
          (Shadow.fill mem len pgd va a s).1 =
            { (Shadow.fillGroup mem len table page (Lane.index va 0).toNat
                (t.store page (Lane.index va 0).toNat want)).1 with
              batched := (Shadow.fillGroup mem len table page (Lane.index va 0).toNat
                (t.store page (Lane.index va 0).toNat want)).1.batched +
                (Shadow.fillGroup mem len table page (Lane.index va 0).toNat
                  (t.store page (Lane.index va 0).toNat want)).2 } ∧
          Shadow.fillActs mem len pgd va a s =
            (Shadow.preStores s va).map .store ++
              Shadow.descendActs va (Shadow.midOf s va) ROOT 0 ++
              List.map Shadow.Act.store (⟨page, (Lane.index va 0).toNat, want⟩ ::
                Shadow.groupStores mem len table page (Lane.index va 0).toNat
                  (List.range' ((Lane.index va 0).toNat / Shadow.BATCH * Shadow.BATCH)
                    Shadow.BATCH)
                  (t.store page (Lane.index va 0).toNat want))) := by
  unfold Shadow.fill Shadow.fillActs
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
      rw [Shadow.leafTable_midOf]
      by_cases hrel : s.relevels va = true
      · rw [ite_eq_left hrel, ite_eq_left hrel]
        exact Or.inr (Or.inl ⟨hrel, rfl, rfl⟩)
      rw [ite_eq_right hrel, ite_eq_right hrel]
      cases hd : Shadow.leafTable.descend va (Shadow.midOf s va) ROOT 0 with
      | mk t r =>
        refine Or.inr (Or.inr ⟨by simpa using hrel, table, want, t, r, rfl, ?_⟩)
        cases r with
        | none => exact Or.inl ⟨rfl, rfl, rfl⟩
        | some page =>
          refine Or.inr ⟨page, rfl, ?_, rfl⟩
          simp only [Shadow.leafTable.found]
          generalize Shadow.fillGroup mem len table page (Lane.index va 0).toNat
            (t.store page (Lane.index va 0).toNat want) = g
          obtain ⟨g1, g2⟩ := g
          simp only []
          split <;> rfl

/-- A fill that does not re-level makes these runs: the drop for room's clear of the root, looking
like the state before; each new table's zeros, barrier and link (`descend_chain`); then the leaf and
`fill_group`'s stores, each image looking like the fill's end state, in the run of the state the
descent ends at. When the path fits (`keep`), no tree is dropped. -/
theorem fill_chain {len : Word} {s : State} (hinv : Shadow.Inv len s) (mem : Word → Option Word)
    (pgd va : Word) (a : Access) (hrl : s.wouldRelevel va = false) {keep : Prop}
    (hkeep : keep → s.fits (s.missing va) = true) :
    OpChains len s (Shadow.fill mem len pgd va a s).1 keep
      (Shadow.fillActs mem len pgd va a s) := by
  intro Img Run G hI hR hG rest h
  have hc := hinv.core
  have hsh := hinv.1.shape
  have hrel : s.relevels va = false := by rw [← Shadow.would_relevel_eq hsh]; exact hrl
  have hkl := (Shadow.fill_keeps hinv mem pgd va a hrl).1
  have hcore' : Core len (Shadow.fill mem len pgd va a s).1 :=
    (inv_fill mem pgd va a hinv (Prod.eta _).symm).1.core
  obtain ⟨hcm, hsm, -, -, hpre⟩ := Shadow.mid_keeps hinv hrel
  have hmid : keep → Shadow.midOf s va = s := fun hk => by
    rcases Shadow.mid_cases hrel with ⟨-, e, -⟩ | ⟨e, -⟩
    · exact e
    · rw [hkeep hk] at e; cases e
  have hms : Lev (Shadow.midOf s va) s := by
    rcases Shadow.mid_cases hrel with ⟨-, e, -⟩ | ⟨-, -, e, -⟩ <;> rw [e]
    · exact Lev.refl s
    · exact fun p k h => ((Shadow.clearAll_spec hc).2.1 p k).mp h
  have hprez : ∀ st ∈ Shadow.preStores s va, st.value = 0 := by
    rcases Shadow.mid_cases hrel with ⟨-, -, e⟩ | ⟨-, -, -, e⟩ <;> rw [e]
    · intro _ h; cases h
    · exact Shadow.clearAllStores_zero s
  have hpoolm : (Shadow.midOf s va).poolIpa = s.poolIpa ∧ (Shadow.midOf s va).pages = s.pages := by
    have h1 := (Shadow.apply_poolOnly s (Shadow.preStores s va))
    exact ⟨hpre.1.symm.trans h1.1, hpre.2.1.symm.trans h1.2.1⟩
  rcases fill_acts_cases mem len pgd va a s with ⟨e1, e2⟩ | ⟨h', -⟩ |
    ⟨-, table, want, t, r, hd, hr⟩
  · rw [e2]
    refine ⟨s, h, ⟨hc, rfl, rfl, Grows.refl keep s, by rw [e1]; exact Grows.refl keep s⟩,
      by rw [e1]; exact Grows.refl keep s⟩
  · rw [hrel] at h'
    cases h'
  generalize hs' : (Shadow.fill mem len pgd va a s).1 = s' at hkl hcore' hr hI hR
  have hdspec := Shadow.descend_spec (len := len) va ROOT (Shadow.midOf s va) 0 (Nat.le_refl _)
    hcm rfl
  rw [hd] at hdspec
  obtain ⟨hct, hkt, -, -, hlev, hipat, hpagest, -, -, -, hres⟩ := hdspec
  -- The end state has the descent's levels and tables.
  have hts : Grows keep t s' ∧ Grows keep s' t ∧ t.poolIpa = s'.poolIpa := by
    rcases hr with ⟨-, e, -⟩ | ⟨page, rfl, e, -⟩
    · rw [e]; exact ⟨Grows.refl keep t, Grows.refl keep t, rfl⟩
    · have hpo := (Shadow.PoolOnly.store (Shadow.PoolOnly.refl t) page (Lane.index va 0).toNat
        want).trans (Shadow.fillGroup_poolOnly mem len table page (Lane.index va 0).toNat
          (t.store page (Lane.index va 0).toNat want))
      have hlv : ∀ p k, s'.HasLevel p k ↔ t.HasLevel p k := by
        rw [e]; exact fun p k => hpo.hasLevel p k
      obtain ⟨hfg, -⟩ := Shadow.fillGroup_stores mem len table page (Lane.index va 0).toNat
        (t.store page (Lane.index va 0).toNat want)
      have hts1 := Shadow.State.store_shape hct.shape page (Lane.index va 0).toNat want
      have hpg : t.HasLevel page 0 :=
        (Shadow.State.tableAt_live hct va ROOT page (Nat.le_refl _) (hres page rfl)).hasLevel
      have hipa' : s'.poolIpa = t.poolIpa := by
        rw [e]; show (Shadow.fillGroup _ _ _ _ _ _).1.poolIpa = _; rw [hfg]
        exact (Shadow.apply_poolOnly _ _).1
      have hpages' : s'.pages = t.pages := by
        rw [e]; show (Shadow.fillGroup _ _ _ _ _ _).1.pages = _; rw [hfg]
        exact (Shadow.apply_poolOnly _ _).2.1
      have hld : ∀ q k j, t.Live q k → 0 < k → s'.load q j = t.load q j := by
        intro q k j hq hk0
        have hne : page ≠ q := fun e' => by
          have := hct.lists.unique hpg (by rw [e']; exact hq.hasLevel)
          omega
        rw [e]
        show (Shadow.fillGroup _ _ _ _ _ _).1.load q j = _
        rw [hfg, Shadow.load_apply_other hts1 (fun st hst => by
          rw [Shadow.groupStores_page mem len table page _ _ _ st hst]; exact hne),
          Shadow.load_store_any hct.shape, ite_eq_right fun e' => hne e'.1]
      have htabeq := Shadow.tableAt_eq_of_tables hct hipa' hpages' hld
      exact ⟨⟨fun p k h => (hlv p k).mpr h,
        fun _ va' n p hn hp => by rw [htabeq va' n hn]; exact hp⟩,
        ⟨fun p k h => (hlv p k).mp h, fun _ va' n p hn hp => by rw [← htabeq va' n hn]; exact hp⟩,
        hipa'.symm⟩
  have hst : Grows keep s t := ⟨fun p k h => hlev p k (hsm p k h), fun hk => by
    have := hkt.1; rw [hmid hk] at this; exact this⟩
  have hsmid : Grows keep s (Shadow.midOf s va) :=
    ⟨hsm, fun hk => by rw [hmid hk]; exact Tab.refl s⟩
  have hmids : Grows keep (Shadow.midOf s va) s :=
    ⟨hms, fun hk => by rw [hmid hk]; exact Tab.refl s⟩
  have hrs : Run s := hR s ⟨hc, rfl, rfl, Grows.refl keep s, hst.trans hts.1⟩
  have hleafs : keep → LeavesIn s s' s := fun _ _ _ h => Or.inl h
  -- The drop for room's clear, then the descent.
  have h1 := chain_zeros hI hc hsh (Shadow.SamePool.refl s) hleafs (Shadow.preStores s va)
    (zero_bit hprez) h
  have h2 : Chain Img Run G (Shadow.midOf s va)
      ((Shadow.actImages s ((Shadow.preStores s va).map .store)).reverse ++ rest) :=
    .split hrs (hG _ _ hsmid) (hG _ _ hmids) h1
  have hus := Shadow.apply_shape hsh (Shadow.preStores s va)
  have h3 := descend_chain hI hR hG va ROOT (Shadow.midOf s va) 0
    (s.apply (Shadow.preStores s va))
    ((Shadow.actImages s ((Shadow.preStores s va).map .store)).reverse ++ rest) (Nat.le_refl _)
    hcm rfl hus hpre hpoolm.1 hpoolm.2 hsmid
    (fun hk _ _ hd' => by rw [hmid hk] at hd'; exact Or.inl hd') (by rw [hd]; exact hts.1) h2
  rw [hd] at h3
  have hrun_t : OpRun len s s' keep t :=
    ⟨hct, hipat.trans hpoolm.1, hpagest.trans hpoolm.2, hst, hts.1⟩
  rcases hr with ⟨rfl, -, e2⟩ | ⟨page, rfl, e1, e2⟩
  · rw [e2, List.append_nil, actImages_append, Shadow.Act.stores_map, List.reverse_append,
      List.append_assoc]
    exact ⟨t, h3, hrun_t, hts.2.1⟩
  rw [e2, actImages_append, actImages_append, Shadow.Act.stores_append, Shadow.Act.stores_map,
    Shadow.descendActs_stores, Shadow.apply_append, List.reverse_append, List.reverse_append,
    List.append_assoc, List.append_assoc]
  -- The leaf and `fill_group`'s stores: each image looks like the fill's end state.
  refine ⟨t, chain_stores _ _ _ (fun n hn hle => ?_) h3, hrun_t, hts.2.1⟩
  have hdt := Shadow.descendStores_apply va ROOT (Shadow.midOf s va) 0 hcm.shape
  rw [hd] at hdt
  have hut : ((s.apply (Shadow.preStores s va)).apply
      (Shadow.descendStores va (Shadow.midOf s va) ROOT 0)).SamePool t :=
    Shadow.SamePool.trans (Shadow.SamePool.apply hus hcm.shape hpre _) hdt
  have hus2 := Shadow.apply_shape hus (Shadow.descendStores va (Shadow.midOf s va) ROOT 0)
  obtain ⟨hfg, hfresh⟩ := Shadow.fillGroup_stores mem len table page (Lane.index va 0).toNat
    (t.store page (Lane.index va 0).toNat want)
  have hts1 := Shadow.State.store_shape hct.shape page (Lane.index va 0).toNat want
  have hload : ∀ q j, s'.load q j = ((t.store page (Lane.index va 0).toNat want).apply
      (Shadow.groupStores mem len table page (Lane.index va 0).toNat
        (List.range' ((Lane.index va 0).toNat / Shadow.BATCH * Shadow.BATCH) Shadow.BATCH)
        (t.store page (Lane.index va 0).toNat want))).load q j := by
    intro q j; rw [e1, ← hfg]; rfl
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  simp only [List.take_succ_cons, Shadow.apply_cons]
  have hsp := Shadow.SamePool.apply (Shadow.State.store_shape hus2 _ _ _) hts1
    (Shadow.SamePool.store hus2 hct.shape hut page (Lane.index va 0).toNat want)
    ((Shadow.groupStores mem len table page (Lane.index va 0).toNat
      (List.range' ((Lane.index va 0).toNat / Shadow.BATCH * Shadow.BATCH) Shadow.BATCH)
      (t.store page (Lane.index va 0).toNat want)).take n')
  have hpo := (Shadow.PoolOnly.store (Shadow.PoolOnly.refl t) page (Lane.index va 0).toNat
    want).trans (Shadow.fillGroup_poolOnly mem len table page (Lane.index va 0).toNat
      (t.store page (Lane.index va 0).toNat want))
  have hpg : t.HasLevel page 0 :=
    (Shadow.State.tableAt_live hct va ROOT page (Nat.le_refl _) (hres page rfl)).hasLevel
  have hipa' : s'.poolIpa = t.poolIpa := by
    rw [e1]; show (Shadow.fillGroup _ _ _ _ _ _).1.poolIpa = _; rw [hfg]
    exact (Shadow.apply_poolOnly _ _).1
  have hpages' : s'.pages = t.pages := by
    rw [e1]; show (Shadow.fillGroup _ _ _ _ _ _).1.pages = _; rw [hfg]
    exact (Shadow.apply_poolOnly _ _).2.1
  have hlv : ∀ p k, s'.HasLevel p k ↔ t.HasLevel p k := by
    rw [e1]; exact fun p k => hpo.hasLevel p k
  have hwd : ∀ q k, t.HasLevel q k → 0 < k → ∀ j, s'.load q j = t.load q j := by
    intro q k hq hk0 j
    have hne : page ≠ q := fun e' => by
      have := hct.lists.unique hpg (by rw [e']; exact hq)
      omega
    rw [hload q j, Shadow.load_apply_other hts1 (fun st hst => by
      rw [Shadow.groupStores_page mem len table page _ _ _ st hst]; exact hne),
      Shadow.load_store_any hct.shape, ite_eq_right fun e' => hne e'.1]
  have hap := Shadow.apply_poolOnly (t.store page (Lane.index va 0).toNat want)
    ((Shadow.groupStores mem len table page (Lane.index va 0).toNat
      (List.range' ((Lane.index va 0).toNat / Shadow.BATCH * Shadow.BATCH) Shadow.BATCH)
      (t.store page (Lane.index va 0).toNat want)).take n')
  refine hI t _ ⟨Shadow.apply_shape (Shadow.State.store_shape hus2 _ _ _) _, s', hcore',
    Shadow.Inert.same hsp ⟨hap.1.trans hipa'.symm, hap.2.1.trans hpages'.symm,
      fun q k _ j => ?_⟩, ⟨hipa', hpages', hlv, hwd⟩, fun _ _ _ h => Or.inr h⟩
  rw [hload q j]
  exact Shadow.fresh_take hts1 hfresh n' q j

/-- A clear writes only zeros and keeps every level, and, when `keep`, every table: its images
look like the state before it, in one run. -/
theorem zeros_chains {len : Word} {s s' : State} (hc : Core len s) {keep : Prop}
    (hlev : ∀ p l, s'.HasLevel p l ↔ s.HasLevel p l) (htab : keep → Tab s s' ∧ Tab s' s)
    (l : List Shadow.Store) (hz : ∀ st ∈ l, st.value = 0) :
    OpChains len s s' keep (l.map .store) := by
  intro Img Run G hI _ _ rest h
  exact ⟨s, chain_zeros hI hc hc.shape (Shadow.SamePool.refl s) (fun _ _ _ h => Or.inl h) l
    (zero_bit hz) h, ⟨hc, rfl, rfl, Grows.refl keep s,
      ⟨fun p k h => (hlev p k).mpr h, fun hk => (htab hk).1⟩⟩,
    ⟨fun p k h => (hlev p k).mp h, fun hk => (htab hk).2⟩⟩

/-- No acts: the chain stays. -/
theorem nil_chains {len : Word} {s : State} (hc : Core len s) {keep : Prop} :
    OpChains len s s keep [] :=
  fun _ _ _ _ _ _ _ h => ⟨s, h, ⟨hc, rfl, rfl, Grows.refl keep s, Grows.refl keep s⟩,
    Grows.refl keep s⟩

/-- `fill`'s re-level flag and drop: a fill that leaves the re-level flag clear changes nothing or
does not re-level, and, unless it dropped the tree, its path fits. -/
theorem fill_flags {len : Word} {s : State} (hinv : Shadow.Inv len s) (mem : Word → Option Word)
    (pgd va : Word) (a : Access)
    (h : (Shadow.fill mem len pgd va a s).1.relevelled = false) :
    ((Shadow.fill mem len pgd va a s).1 = s ∧ Shadow.fillActs mem len pgd va a s = []) ∨
      (s.wouldRelevel va = false ∧
        ((Shadow.fill mem len pgd va a s).1.dropped = false → s.fits (s.missing va) = true)) := by
  rcases fill_acts_cases mem len pgd va a s with ⟨e1, e⟩ | ⟨-, e1, -⟩ |
    ⟨hrel, table, want, t, r, hd, hr⟩
  · exact Or.inl ⟨e1, e⟩
  · rw [e1] at h
    cases h
  right
  have hcm := (Shadow.mid_keeps hinv hrel).1
  have hds := Shadow.descend_spec (len := len) va ROOT (Shadow.midOf s va) 0 (Nat.le_refl _) hcm
    rfl
  rw [hd] at hds
  have hfl : (Shadow.fill mem len pgd va a s).1.dropped = (Shadow.midOf s va).dropped := by
    rcases hr with ⟨-, e, -⟩ | ⟨page, -, e, -⟩
    · rw [e]; exact hds.2.2.2.2.2.2.2.1
    · rw [e]
      have hpo := (Shadow.PoolOnly.store (Shadow.PoolOnly.refl t) page (Lane.index va 0).toNat
        want).trans (Shadow.fillGroup_poolOnly mem len table page (Lane.index va 0).toNat
          (t.store page (Lane.index va 0).toNat want))
      exact hpo.2.2.2.2.2.1.trans hds.2.2.2.2.2.2.2.1
  refine ⟨by rw [Shadow.would_relevel_eq hinv.1.shape]; exact hrel, fun hdr => ?_⟩
  rcases Shadow.mid_cases hrel with ⟨hf, -⟩ | ⟨-, -, e, -⟩
  · exact hf
  · rw [hfl, e] at hdr
    cases hdr

end Img


namespace RSys

open Img
open Sys (Cpu LeafOk WalkOk Placed SeenLeaf SeenWalk Event upgradeOp StubRun)

/-! The operation owed, read as what it removes. -/

/-- `y` removes at least what `x` removes. -/
structure Wider (x y : TlbOp) : Prop where
  hits : ∀ e, x.Hits e → y.Hits e
  covers : ∀ va, x.Covers va → y.Covers va
  wide : x.Wide → y.Wide
  vm : x = .vm → y = .vm

theorem Wider.refl (x : TlbOp) : Wider x x := ⟨fun _ h => h, fun _ h => h, id, id⟩

theorem wider_merge_left (x y : TlbOp) : Wider x (Tlb.merge x y) :=
  ⟨fun _ h => hits_merge (Or.inl h), fun va h => (merge_widens x y).1 va (Or.inl h),
    fun h => wide_merge (Or.inl h), fun h => vm_merge (Or.inl h)⟩

theorem wide_hits {x : TlbOp} (h : x.Wide) (e : Hw.LeafEntry) : x.Hits e := by
  cases x <;> first | trivial | exact h.elim

theorem wide_covers {x : TlbOp} (h : x.Wide) (va : Word) : x.Covers va := by
  cases x <;> first | trivial | exact h.elim

theorem vm_wide : TlbOp.Wide .vm := trivial

theorem wider_wide {x y : TlbOp} (hy : y.Wide) (hvm : x = .vm → y = .vm) : Wider x y :=
  ⟨fun e _ => wide_hits hy e, fun va _ => wide_covers hy va, fun _ => hy, hvm⟩

theorem merge_assoc (x y z : TlbOp) :
    Tlb.merge (Tlb.merge x y) z = Tlb.merge x (Tlb.merge y z) := by
  cases x <;> cases y <;> cases z <;> try rfl
  all_goals
    simp only [Tlb.merge_pages]
    repeat' split
  all_goals try rfl
  all_goals
    simp only [merge_none_right, Tlb.merge_pages, List.append_assoc]
    repeat' split
  all_goals first
    | rfl
    | (exfalso; simp only [List.length_append, gt_iff_lt] at *; omega)

/-- What a host step does to the operation owed: it removes at least what was owed before, and
also what the step's own operation and its flags ask for. -/
theorem host_wider (R P op : TlbOp) {s s' : Shadow.State}
    (hdr : s.dropped = true → s'.dropped = true)
    (hrl : s.relevelled = true → s'.relevelled = true) :
    Wider (Tlb.merge R (Sys.owedOf P s)) (Tlb.merge R (Sys.owedOf (Tlb.merge P op) s')) ∧
    (∀ va, op.Covers va ∨ s'.dropped = true ∨ s'.relevelled = true →
      (Tlb.merge R (Sys.owedOf (Tlb.merge P op) s')).Covers va) ∧
    (op.Wide ∨ s'.dropped = true ∨ s'.relevelled = true →
      (Tlb.merge R (Sys.owedOf (Tlb.merge P op) s')).Wide) ∧
    (s'.relevelled = true → Tlb.merge R (Sys.owedOf (Tlb.merge P op) s') = .vm) := by
  have hvm : Tlb.merge R (Sys.owedOf P s) = .vm →
      Tlb.merge R (Sys.owedOf (Tlb.merge P op) s') = .vm := fun h => by
    rcases merge_eq_vm h with h | h
    · rw [h]; exact merge_vm_left _
    · rcases Sys.vm_owed h with h | h
      · rw [Sys.owed_vm (Or.inl (vm_merge (Or.inl h)))]; exact merge_vm_right _
      · rw [Sys.owed_vm (Or.inr (hrl h))]; exact merge_vm_right _
  have hrv : s'.relevelled = true → Tlb.merge R (Sys.owedOf (Tlb.merge P op) s') = .vm :=
    fun h => by rw [Sys.owed_vm (Or.inr h)]; exact merge_vm_right _
  cases hr' : s'.relevelled with
  | true =>
    have e := hrv hr'
    rw [e]
    exact ⟨wider_wide vm_wide fun _ => rfl, fun _ _ => trivial, fun _ => trivial, fun _ => rfl⟩
  | false =>
    have hr : s.relevelled = false := by
      cases h : s.relevelled
      · rfl
      · rw [hrl h] at hr'; cases hr'
    cases hd' : s'.dropped with
    | true =>
      have hw : (Tlb.merge R (Sys.owedOf (Tlb.merge P op) s')).Wide := by
        apply wide_merge (Or.inr _)
        unfold Sys.owedOf
        apply wide_merge (Or.inr _)
        simp [Shadow.takePending, hr', hd', TlbOp.Wide]
      exact ⟨wider_wide hw hvm, fun va _ => wide_covers hw va, fun _ => hw, fun h => by
        cases h⟩
    | false =>
      have hd : s.dropped = false := by
        cases h : s.dropped
        · rfl
        · rw [hdr h] at hd'; cases hd'
      have e1 : Sys.owedOf P s = P := by
        unfold Sys.owedOf; simp [Shadow.takePending, hr, hd, merge_none_right]
      have e2 : Sys.owedOf (Tlb.merge P op) s' = Tlb.merge P op := by
        unfold Sys.owedOf; simp [Shadow.takePending, hr', hd', merge_none_right]
      rw [e1, e2, ← merge_assoc]
      refine ⟨wider_merge_left _ _, fun va h => ?_, fun h => ?_, fun h => by cases h⟩
      · rcases h with h | h | h
        · exact (merge_widens _ _).1 va (Or.inr h)
        · cases h
        · cases h
      · rcases h with h | h | h
        · exact wide_merge (Or.inr h)
        · cases h
        · cases h

/-- The orders `prepare_entry` publishes, read back, remove at least what was owed. -/
theorem wider_readback (o : TlbOp) : Wider o (readback o) := by
  have e := ofWords_words o []
  unfold readback
  rw [e]
  cases o with
  | pages p =>
    simp only []
    by_cases hp : Tlb.MAX_PAGES < p.length
    · rw [ite_eq_left hp]
      exact wider_wide trivial fun h => by cases h
    · rw [ite_eq_right hp]
      by_cases h0 : p = []
      · subst h0
        rw [ite_eq_left rfl]
        refine ⟨fun _ h => ?_, fun _ h => ?_, fun h => h.elim, fun h => nomatch h⟩
        · obtain ⟨_, hv, _⟩ := h
          exact nomatch hv
        · exact nomatch h
      · rw [ite_eq_right h0]
        exact Wider.refl _
  | _ => exact Wider.refl _

/-- Nothing pending, no flag and no published orders: nothing owed. -/
theorem toPublish_none {st : State} (hp : st.pending = .none) (hd : st.shadow.dropped = false)
    (hr : st.shadow.relevelled = false) (ho : st.orders = .none) : st.toPublish = .none := by
  unfold State.toPublish Sys.owedOf
  rw [hp, ho]
  simp [Shadow.takePending, hd, hr]
  rfl

theorem publish_toPublish (st : State) : st.publish.toPublish = readback st.toPublish := by
  show Tlb.merge (readback st.toPublish) (Sys.owedOf .none (Shadow.takePending st.shadow).1) = _
  unfold Sys.owedOf
  simp [Shadow.takePending, merge_none_right]

/-! The invariant. -/

/-- An image of `seen` in a run with state `M`, for shadow `s` and the operation `O` owed: it looks
to walks like a state with `M`'s levels and words above the last level, whose leaves, unless `O`
flushes the ASID, are `s`'s or ones `O` removes. -/
def ImgOk (len : Word) (s : Shadow.State) (O : TlbOp) (M u : Shadow.State) : Prop :=
  u.Shape ∧ ∃ m, Shadow.Core len m ∧ Shadow.Inert u m ∧ Same m M ∧
    (¬ O.Wide → ∀ va d, m.leafOf va = some d → s.leafOf va = some d ∨ O.Covers va)

/-- A run's state `M`, for shadow `s`, the operation `O` owed and cache `c`: `s` has its levels,
and, unless `O` flushes the ASID, its tables; every walk entry a walk could start below links a
page of `M` with its level, and, unless the ASID is flushed, the table of `M`'s walk. -/
def RunOk (k : Cpu) (len : Word) (s : Shadow.State) (O : TlbOp) (c : Hw.Cache)
    (M : Shadow.State) : Prop :=
  Shadow.Core len M ∧ M.poolIpa = k.poolIpa ∧ Grows (¬ O.Wide) M s ∧
    ∀ w ∈ c.walks, SeenWalk k w → Placed M w ∧ (¬ O.Wide → WalkOk M w)

/-- The images of `seen` in runs, the newest one's state with the shadow's levels and tables. -/
def SeenOk (k : Cpu) (len : Word) (s : Shadow.State) (O : TlbOp) (c : Hw.Cache)
    (seen : List (Option Shadow.State)) : Prop :=
  ∃ M, Chain (ImgOk len s O) (RunOk k len s O c) (Grows (¬ O.Wide)) M seen ∧
    RunOk k len s O c M ∧ Grows (¬ O.Wide) s M

/-- What every reachable state of the two-vCPU model keeps. -/
structure RGood (k : Cpu) (st : State) : Prop where
  good : Good k st
  el0 : st.ring = .el0 → st.word = Ring.IDLE
  posted : st.word = Ring.POSTED → st.ring = .stub
  /-- After an answer or a hand, until the take: nothing pending, no flag, `seen` the current
  image alone. -/
  answered : st.word = Ring.ANSWERED → st.ring = .stub ∧ st.pending = .none ∧
    st.shadow.dropped = false ∧ st.shadow.relevelled = false ∧ st.seen = [some st.shadow]
  /-- EL0 runs, on either vCPU, only with nothing owed. -/
  idle : (st.exitRun = true ∨ st.ring = .el0) → st.pending = .none ∧
    st.shadow.dropped = false ∧ st.shadow.relevelled = false ∧ st.orders = .none ∧
    st.seen = [some st.shadow]
  leaves : ∀ e ∈ st.cache.leaves, SeenLeaf k e →
    (LeafOk st.shadow e ∨ st.toPublish.Hits e) ∧ (Hw.global e.desc = false ∨ st.toPublish = .vm)
  seen : st.toPublish ≠ .vm → SeenOk k st.len st.shadow st.toPublish st.cache st.seen
  prov : ∀ va d, st.shadow.leafOf va = some d → Sys.Prov st.hist va d
  legal : ∀ newer va a pa older, st.hist = newer ++ Event.access va a pa :: older →
    Sys.Legal older va a pa

theorem Good.root {k : Cpu} {st : State} (hg : Good k st) :
    k.root &&& Hw.ADDR = st.shadow.poolIpa := by
  rw [hg.ipa]; exact k.root_addr

/-- Each walk entry a walk could start below agrees with the shadow or the owed operation removes
every walk entry of the ASID, and links a page with its level unless a flush of the VM is owed. -/
theorem RGood.walks {k : Cpu} {st : State} (hg : RGood k st) :
    ∀ w ∈ st.cache.walks, SeenWalk k w →
      (WalkOk st.shadow w ∨ st.toPublish.Wide) ∧ (Placed st.shadow w ∨ st.toPublish = .vm) := by
  intro w hw hs
  by_cases hv : st.toPublish = .vm
  · rw [hv]; exact ⟨Or.inr trivial, Or.inr rfl⟩
  obtain ⟨M, -, ⟨-, hipa, hgr, hcw⟩, -⟩ := hg.seen hv
  have hipa' : st.shadow.poolIpa = M.poolIpa := by rw [hg.good.ipa, hipa]
  obtain ⟨hp, hwk⟩ := hcw w hw hs
  refine ⟨?_, Or.inl (hgr.1.placed hipa' hp)⟩
  by_cases hwd : st.toPublish.Wide
  · exact Or.inr hwd
  · exact Or.inl (Grows.walkOk ⟨hgr.1, fun _ => hgr.2 hwd⟩ hipa' (hwk hwd))

/-- While EL0 runs, on either vCPU, every entry EL0 could use agrees with the shadow and no leaf
entry is global. -/
theorem RGood.allOk {k : Cpu} {st : State} (hg : RGood k st)
    (hrun : st.exitRun = true ∨ st.ring = .el0) : Sys.AllOk k st.shadow st.cache := by
  obtain ⟨hp, hd, hr, ho, -⟩ := hg.idle hrun
  have hn := toPublish_none hp hd hr ho
  refine ⟨fun e he hs => ?_, fun w hw hs => ?_⟩
  · have h := hg.leaves e he hs
    rw [hn] at h
    exact ⟨h.1.resolve_right id, h.2.resolve_right (by intro h; cases h)⟩
  · have h := (hg.walks w hw hs).1
    rw [hn] at h
    exact h.resolve_right id

/-- While EL0 runs, on either vCPU, what the CPU translates a user address with is the shadow's
leaf for it. -/
theorem RGood.fetch {k : Cpu} {st : State} (hg : RGood k st)
    (hrun : st.exitRun = true ∨ st.ring = .el0) {pool : Word → Option Word}
    (hv : PoolView st.shadow pool) {va d : Word} (hf : Hw.Fetch st.cache pool k.root k.asid va d) :
    st.shadow.leafOf (untag va) = some d := by
  have hall := hg.allOk hrun
  have hroot := hg.good.root
  have hinv := hg.good.inv
  cases hf with
  | hit e hr he hu =>
    have hpg : Hw.page va = e.vpn := by
      simp only [Hw.LeafEntry.usable, Bool.and_eq_true, beq_iff_eq] at hu
      exact hu.1.symm
    exact (hall.1 e he ⟨va, hr, hu⟩).1 va hr hpg
  | walk n t n' t' l hr hs hws hrd hlf =>
    obtain ⟨hn', p', hp', ht', hri, -⟩ := Sys.walk_read k hinv hroot hv hall.2 hr hs hws hrd
    obtain ⟨rfl, h3, hct, -, hleaf⟩ := Shadow.walk_leaf hinv.core hr hn' hp' ht' hri hlf
    rw [Hw.asPage_page l _ h3 hct]
    exact hleaf

/-- A leaf entry that agrees with `m` agrees with `s` or `O` removes it, when each leaf of `m` is
`s`'s or `O` covers its page. -/
theorem leafOk_of {s m : Shadow.State} {O : TlbOp} {e : Hw.LeafEntry}
    (h : ∀ va d, m.leafOf va = some d → s.leafOf va = some d ∨ O.Covers va) (he : LeafOk m e) :
    LeafOk s e ∨ O.Hits e := by
  by_cases hok : LeafOk s e
  · exact Or.inl hok
  · right
    have hex : ∃ va, Hw.inRange va = true ∧ Hw.page va = e.vpn ∧
        s.leafOf (untag va) ≠ some (Hw.asPage e.level e.desc e.vpn) := by
      refine Classical.byContradiction fun hne => hok fun va hr hp => ?_
      exact Classical.byContradiction fun h' => hne ⟨va, hr, hp, h'⟩
    obtain ⟨va, hr, hp, hne⟩ := hex
    rcases h _ _ (he va hr hp) with h1 | h1
    · exact absurd h1 hne
    · exact covers_hits h1 hp

/-! A fill from an image of `seen`. -/

/-- A fill from an image of `seen` (`SeenFill`) keeps the leaf clause and the runs, with the
barrier floor. -/
theorem seen_fill {k : Cpu} {len : Word} {s : Shadow.State} {O : TlbOp}
    {seen seen' : List (Option Shadow.State)} {c c' : Hw.Cache}
    (hl : ∀ e ∈ c.leaves, SeenLeaf k e →
      (LeafOk s e ∨ O.Hits e) ∧ (Hw.global e.desc = false ∨ O = .vm))
    (hseen : SeenOk k len s O c seen) (hf : SeenFill k seen c seen' c') :
    (∀ e ∈ c'.leaves, SeenLeaf k e →
      (LeafOk s e ∨ O.Hits e) ∧ (Hw.global e.desc = false ∨ O = .vm)) ∧
    SeenOk k len s O c' seen' := by
  obtain ⟨M, hch, hrun, hgs⟩ := hseen
  cases hf with
  | @mk newer older img pool _ _ hv hfill =>
  obtain ⟨Mi, ⟨hish, m, hmc, hmi, hsame, hml⟩, hruni, hgi, hfloor⟩ :=
    Chain.floor (Grows.refl _) (fun _ _ _ h₁ h₂ => h₁.trans h₂) hch hrun newer rfl
  obtain ⟨hmic, hmipa, hmig, hmiw⟩ := hruni
  have hroot : k.root &&& Hw.ADDR = m.poolIpa := by rw [hsame.1, hmipa]; exact k.root_addr
  obtain ⟨hpw, hpl⟩ := img_fill_placed k hmc hish hmi hroot hv hfill
    (fun w hw hs => (hsame.placed w).mpr (hmiw w hw hs).1)
  have hok : ¬ O.Wide → (∀ w ∈ c'.walks, SeenWalk k w → WalkOk m w) ∧
      (∀ e ∈ c'.leaves, SeenLeaf k e → e ∈ c.leaves ∨ (LeafOk m e ∧ Hw.global e.desc = false)) :=
    fun hnw => img_fill_ok k hmc hish hmi hroot hv hfill
      (fun w hw hs => (hsame.walkOk hmic w).mpr ((hmiw w hw hs).2 hnw))
  have hR : ∀ R, RunOk k len s O c R → Grows (¬ O.Wide) Mi R → RunOk k len s O c' R := by
    intro R ⟨hrc, hripa, hrg, _⟩ hgr
    have hipa' : R.poolIpa = Mi.poolIpa := by rw [hripa, hmipa]
    refine ⟨hrc, hripa, hrg, fun w hw hs => ⟨hgr.1.placed hipa' ((hsame.placed w).mp
      (hpw w hw hs)), fun hnw => ?_⟩⟩
    exact Grows.walkOk ⟨hgr.1, fun _ => hgr.2 hnw⟩ hipa'
      ((hsame.walkOk hmic w).mp ((hok hnw).1 w hw hs))
  refine ⟨fun e he hs => ?_, ⟨M, hfloor _ hR, hR M hrun hgi, hgs⟩⟩
  by_cases hnw : O.Wide
  · rcases hpl e he with h | ⟨-, hg⟩
    · exact hl e h hs
    · exact ⟨Or.inr (wide_hits hnw e), Or.inl hg⟩
  · rcases (hok hnw).2 e he hs with h | ⟨hlo, hg⟩
    · exact hl e h hs
    · exact ⟨leafOk_of (hml hnw) hlo, Or.inl hg⟩

theorem seen_fills {k : Cpu} {len : Word} {s : Shadow.State} {O : TlbOp}
    {seen : List (Option Shadow.State)} {c c' : Hw.Cache} (hf : SeenFills k seen c c') :
    (∀ e ∈ c.leaves, SeenLeaf k e →
      (LeafOk s e ∨ O.Hits e) ∧ (Hw.global e.desc = false ∨ O = .vm)) →
    SeenOk k len s O c seen →
    (∀ e ∈ c'.leaves, SeenLeaf k e →
      (LeafOk s e ∨ O.Hits e) ∧ (Hw.global e.desc = false ∨ O = .vm)) ∧
    ∃ seen', SeenOk k len s O c' seen' := by
  induction hf with
  | done => exact fun hl hs => ⟨hl, _, hs⟩
  | fill h1 _ ih =>
    intro hl hs
    obtain ⟨hl', hs'⟩ := seen_fill hl hs h1
    exact ih hl' hs'

/-! A host step. -/

/-- A host step's leaf clause: what agreed with the shadow agrees with the new one, or the new
operation owed removes it. -/
theorem leaves_host {k : Cpu} {s s' : Shadow.State} {O O' : TlbOp} {c : Hw.Cache}
    (hw : Wider O O')
    (hleaf : ∀ va d, s.leafOf va = some d → s'.leafOf va = some d ∨ O'.Covers va)
    (hl : ∀ e ∈ c.leaves, SeenLeaf k e →
      (LeafOk s e ∨ O.Hits e) ∧ (Hw.global e.desc = false ∨ O = .vm)) :
    ∀ e ∈ c.leaves, SeenLeaf k e →
      (LeafOk s' e ∨ O'.Hits e) ∧ (Hw.global e.desc = false ∨ O' = .vm) := by
  intro e he hs
  obtain ⟨h1, h2⟩ := hl e he hs
  refine ⟨?_, h2.imp id hw.vm⟩
  rcases h1 with h | h
  · exact leafOk_of hleaf h
  · exact Or.inr (hw.hits e h)

/-- A host step's runs: the runs of `seen` stay, for the new shadow and operation owed, and the
operation's images come before them. -/
theorem seen_host {k : Cpu} {len : Word} {s s' : Shadow.State} {O O' : TlbOp} {c : Hw.Cache}
    {seen : List (Option Shadow.State)} {acts : List Shadow.Act}
    (hipa : s.poolIpa = k.poolIpa) (hw : Wider O O') (hO' : O' ≠ .vm)
    (hleaf : ∀ va d, s.leafOf va = some d → s'.leafOf va = some d ∨ O'.Covers va)
    (hlev : Lev s s') (htab : ¬ O'.Wide → Tab s s')
    (hwalks : ∀ w ∈ c.walks, SeenWalk k w →
      (WalkOk s w ∨ O.Wide) ∧ (Placed s w ∨ O = .vm))
    (hops : ∃ keep : Prop, (¬ O'.Wide → keep) ∧ OpChains len s s' keep acts)
    (hseen : SeenOk k len s O c seen) :
    SeenOk k len s' O' c ((Shadow.actImages s acts).reverse ++ seen) := by
  obtain ⟨Mh, hch, hrun0, hgs0⟩ := hseen
  have hk' : ¬ O'.Wide → ¬ O.Wide := fun h h' => h (hw.wide h')
  have hO : O ≠ .vm := fun h => hO' (hw.vm h)
  have hI' : ∀ M u, ImgOk len s O M u → ImgOk len s' O' M u := by
    rintro M u ⟨hu, m, hmc, hmi, hms, hml⟩
    refine ⟨hu, m, hmc, hmi, hms, fun hnw va d hd => ?_⟩
    rcases hml (hk' hnw) va d hd with h | h
    · exact hleaf va d h
    · exact Or.inr (hw.covers va h)
  have hR' : ∀ M, RunOk k len s O c M → RunOk k len s' O' c M := by
    rintro M ⟨hmc, hmipa, hmg, hmw⟩
    refine ⟨hmc, hmipa, ⟨hmg.1.trans hlev, fun hnw => (hmg.2 (hk' hnw)).trans (htab hnw)⟩,
      fun w hw' hs => ⟨(hmw w hw' hs).1, fun hnw => (hmw w hw' hs).2 (hk' hnw)⟩⟩
  have hG' : ∀ M M', Grows (¬ O.Wide) M M' → Grows (¬ O'.Wide) M M' :=
    fun _ _ h => h.weaken hk'
  have hch' := Chain.mono hI' hR' hG' hch
  have hchs : Chain (ImgOk len s' O') (RunOk k len s' O' c) (Grows (¬ O'.Wide)) s seen :=
    .split (hR' Mh hrun0) (hG' _ _ hrun0.2.2.1) (hG' _ _ hgs0) hch'
  obtain ⟨keep, hkk, hopc⟩ := hops
  have hR : ∀ M, OpRun len s s' keep M → RunOk k len s' O' c M := by
    rintro M ⟨hmc, hmipa, -, hsm, hms'⟩
    have hipa' : M.poolIpa = s.poolIpa := hmipa
    refine ⟨hmc, hmipa.trans hipa, hms'.weaken hkk, fun w hw' hs => ⟨?_, fun hnw => ?_⟩⟩
    · exact hsm.1.placed hipa' ((hwalks w hw' hs).2.resolve_right hO)
    · exact Grows.walkOk ⟨hsm.1, fun _ => hsm.2 (hkk hnw)⟩ hipa'
        ((hwalks w hw' hs).1.resolve_right (hk' hnw))
  obtain ⟨M, hchm, hrm, hgm⟩ := hopc (ImgOk len s' O') (RunOk k len s' O' c) (Grows (¬ O'.Wide))
    (fun M u ⟨hu, m, hmc, hmi, hms, hml⟩ => ⟨hu, m, hmc, hmi, hms, fun hnw va d hd => by
      rcases hml (hkk hnw) va d hd with h | h
      · exact hleaf va d h
      · exact Or.inl h⟩)
    hR (fun _ _ h => h.weaken hkk) seen hchs
  exact ⟨M, hchm, hR M hrm, hgm.weaken hkk⟩


/-! The ring word's moves. -/

theorem hand_eq {w w' : Word} (h : Ring.step w .kernel .hand = some w') :
    w = Ring.IDLE ∧ w' = Ring.ANSWERED := by
  simp only [Ring.step] at h
  split at h
  · rename_i hw
    cases h
    exact ⟨hw, rfl⟩
  · cases h

theorem answer_eq {w w' : Word} (h : Ring.step w .kernel .answer = some w') :
    w = Ring.POSTED ∧ w' = Ring.ANSWERED := by
  simp only [Ring.step] at h
  split at h
  · rename_i hw
    cases h
    exact ⟨hw, rfl⟩
  · cases h

theorem post_eq {w w' : Word} (h : Ring.step w .vcpu .post = some w') :
    w = Ring.IDLE ∧ w' = Ring.POSTED := by
  simp only [Ring.step] at h
  split at h
  · rename_i hw
    cases h
    exact ⟨hw, rfl⟩
  · cases h

theorem withdraw_eq {w w' : Word} {a : Ring.Actor} (h : Ring.step w a .withdraw = some w') :
    w = Ring.POSTED ∧ w' = Ring.WITHDRAWN := by
  cases a <;> simp only [Ring.step] at h <;> split at h <;>
    first | (cases h; exact ⟨by assumption, rfl⟩) | cases h

theorem idle_ne_posted : Ring.IDLE ≠ Ring.POSTED := by decide

theorem idle_ne_answered : Ring.IDLE ≠ Ring.ANSWERED := by decide

theorem ff_tt {b : Bool} (h0 : b = false) (h1 : b = true) : False := by
  rw [h0] at h1
  cases h1

/-! Pieces of the steps. -/

theorem toPublish_quiet {st : State} (hp : st.pending = .none) (hd : st.shadow.dropped = false)
    (hr : st.shadow.relevelled = false) : st.toPublish = readback st.orders := by
  unfold State.toPublish Sys.owedOf
  rw [hp]
  simp [Shadow.takePending, hd, hr, merge_none_right]

theorem walkOk_take {s : Shadow.State} {w : Hw.WalkEntry} (h : WalkOk s w) :
    WalkOk (Shadow.takePending s).1 w := by
  obtain ⟨hpl, hwk⟩ := h
  refine ⟨hpl, fun va hva hpre => ?_⟩
  obtain ⟨p, hp, ht⟩ := hwk va hva hpre
  exact ⟨p, (Shadow.tableAt_takePending _ _ _).trans hp, ht⟩

theorem leaves_vm {k : Cpu} {s : Shadow.State} {O : TlbOp} {c : Hw.Cache} (h : O = .vm) :
    ∀ e ∈ c.leaves, SeenLeaf k e →
      (LeafOk s e ∨ O.Hits e) ∧ (Hw.global e.desc = false ∨ O = .vm) := by
  subst h
  exact fun _ _ _ => ⟨Or.inr trivial, Or.inr rfl⟩

/-- `seen` the current image alone, when every walk entry links a page of it. -/
theorem seenOk_single {k : Cpu} {len : Word} {s : Shadow.State} {O : TlbOp} {c : Hw.Cache}
    (hinv : Shadow.Inv len s) (hipa : s.poolIpa = k.poolIpa)
    (hw : ∀ w ∈ c.walks, SeenWalk k w → Placed s w ∧ (¬ O.Wide → WalkOk s w)) :
    SeenOk k len s O c [some s] :=
  ⟨s, .img ⟨hinv.1.shape, s, hinv.core, Shadow.Inert.refl s, Same.refl s,
    fun _ _ _ h => Or.inl h⟩ .nil, ⟨hinv.core, hipa, Grows.refl _ s, hw⟩, Grows.refl _ s⟩

theorem seenOk_walks {k : Cpu} {len : Word} {s : Shadow.State} {O : TlbOp} {c : Hw.Cache}
    {seen : List (Option Shadow.State)} (hipa : s.poolIpa = k.poolIpa)
    (h : SeenOk k len s O c seen) :
    ∀ w ∈ c.walks, SeenWalk k w → (WalkOk s w ∨ O.Wide) ∧ Placed s w := by
  obtain ⟨M, -, ⟨-, hmipa, hgr, hcw⟩, -⟩ := h
  have hipa' : s.poolIpa = M.poolIpa := by rw [hipa, hmipa]
  intro w hw hs
  obtain ⟨hp, hwk⟩ := hcw w hw hs
  refine ⟨?_, hgr.1.placed hipa' hp⟩
  by_cases hwd : O.Wide
  · exact Or.inr hwd
  · exact Or.inl (Grows.walkOk ⟨hgr.1, fun _ => hgr.2 hwd⟩ hipa' (hwk hwd))

/-- Other CPUs' entries a walk of this CPU never starts below change nothing. -/
theorem seenOk_cache {k : Cpu} {len : Word} {s : Shadow.State} {O : TlbOp} {c c' : Hw.Cache}
    {seen : List (Option Shadow.State)} (hc : ∀ w ∈ c'.walks, SeenWalk k w → w ∈ c.walks)
    (h : SeenOk k len s O c seen) : SeenOk k len s O c' seen := by
  obtain ⟨M, hch, hrun, hg⟩ := h
  have hR : ∀ R, RunOk k len s O c R → RunOk k len s O c' R :=
    fun R ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, fun w hw hs => h4 w (hc w hw hs) hs⟩
  exact ⟨M, hch.mono (fun _ _ h => h) hR (fun _ _ h => h), hR M hrun, hg⟩

/-- A fill from `seen` the current image alone leaves it so. -/
theorem seenFill_single {k : Cpu} {x : Option Shadow.State} {L L' : List (Option Shadow.State)}
    {c c' : Hw.Cache} (hf : SeenFill k L c L' c') (hL : L = [x]) : L' = [x] := by
  cases hf with
  | @mk newer older img _ _ _ _ _ =>
    cases newer with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hL
      obtain ⟨h1, h2⟩ := hL
      subst h1 h2
      rfl
    | cons y t =>
      simp only [List.cons_append, List.cons.injEq] at hL
      exact absurd hL.2 (by simp)

/-- `prepare_entry`'s publish, with `seen` cut to the published image by the DSB after it: the
leaf clause and the runs hold for the orders read back. -/
theorem pub_ok {k : Cpu} {st : State} (hg : RGood k st) (hne : st.toPublish ≠ .vm) :
    (∀ e ∈ st.cache.leaves, SeenLeaf k e →
      (LeafOk st.publish.shadow e ∨ st.publish.toPublish.Hits e) ∧
        (Hw.global e.desc = false ∨ st.publish.toPublish = .vm)) ∧
    SeenOk k st.len st.publish.shadow st.publish.toPublish st.cache [some st.publish.shadow] := by
  rw [publish_toPublish]
  have hw := wider_readback st.toPublish
  refine ⟨leaves_host hw (fun va d h => Or.inl h) hg.leaves, ?_⟩
  have hwk := hg.walks
  exact seenOk_single (inv_takePending hg.good.inv).1 hg.good.ipa fun w hw' hs =>
    ⟨(hwk w hw' hs).2.resolve_right hne,
      fun hnw => walkOk_take ((hwk w hw' hs).1.resolve_right fun h => hnw (hw.wide h))⟩

/-- A clear of the whole tree: its zeros keep the runs, and the tables too unless it owes a flush
of the ASID. -/
theorem clearAll_chains {len : Word} {s s' : Shadow.State} {op : TlbOp}
    (hinv : Shadow.Inv len s) (hc : Shadow.clearAll s = (s', op)) :
    ∃ keep : Prop, (¬ op.Wide → keep) ∧
      OpChains len s s' keep ((Shadow.clearAllStores s).map .store) := by
  have hcase := (Shadow.clearAll_spec hinv.core).2.2.2.2.2.2.2.2.2
  rw [hc] at hcase
  refine ⟨op = .none, fun hnw => ?_, zeros_chains hinv.core (inv_clearAll hinv hc).2.1
    (fun hk => ?_) _ (Shadow.clearAllStores_zero s)⟩
  · rcases hcase with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact h1
    · have h1' : op = .asid := h1
      rw [h1'] at hnw
      exact absurd trivial hnw
  · rcases hcase with ⟨-, h2⟩ | ⟨h1, -⟩
    · have h2' : s' = s := h2
      rw [h2']
      exact ⟨Tab.refl s, Tab.refl s⟩
    · have h1' : op = .asid := h1
      rw [h1'] at hk
      cases hk

/-- A range clear: its zeros keep the runs and the tables. -/
theorem clearRange_chains {len : Word} {s s' : Shadow.State} {op : TlbOp} (b e : Word)
    (hinv : Shadow.Inv len s) (hc : Shadow.clearRange b e s = (s', op)) :
    ∃ keep : Prop, (¬ op.Wide → keep) ∧
      OpChains len s s' keep ((Shadow.clearRangeStores b e s).map .store) := by
  have htb := (coverage_clearRange b e hinv hc).2.1
  refine ⟨True, fun _ => trivial, zeros_chains hinv.core (inv_clearRange b e hinv hc).2.1
    (fun _ => ⟨fun va n p hn h => ?_, fun va n p hn h => ?_⟩) _
    (Shadow.clearRangeStores_spec b e s).2⟩
  · rw [htb va n hn]
    exact h
  · rw [← htb va n hn]
    exact h

/-! `RGood` from the start and through every step. -/

theorem rgood_fresh (k : Cpu) (len : Word) (mem : Word → Word) (old : Array (Array Word))
    (c : Hw.Cache) (hist : List Event) (seen : List (Option Shadow.State))
    (hsize : old.size = k.pages) (hrows : ∀ q ∈ old, q.size = ENTRIES)
    (hlegal : ∀ newer va a pa older, hist = newer ++ Event.access va a pa :: older →
      Sys.Legal older va a pa) :
    RGood k (State.fresh k len mem old c hist seen) := by
  have hvm : (State.fresh k len mem old c hist seen).toPublish = .vm := toPublish_vm (Or.inl rfl)
  refine ⟨good_fresh k len mem old c hist seen hsize hrows, (fun h => by cases h),
    (fun h => absurd h idle_ne_posted), (fun h => absurd h idle_ne_answered), fun h => ?_,
    leaves_vm hvm, fun h => absurd hvm h, fun va d h => ?_,
    Sys.legal_cons (fun _ _ _ h => by cases h) hlegal⟩
  · rcases h with h | h <;> cases h
  · exfalso
    have hz : ∀ j, (State.fresh k len mem old c hist seen).shadow.load 0 j = 0 := fun j => by
      show ((oldPool k old).zero 0).load 0 j = 0
      rw [Shadow.State.load_zero, ite_eq_left rfl]
    have h' : (State.fresh k len mem old c hist seen).shadow.leafOf va = some d := h
    rw [Shadow.noLeaf_of_root hz va] at h'
    cases h'

/-- A host step keeps `RGood` when it changes the shadow as a fill or a clear does, with the
images of its acts before `seen`. -/
theorem rgood_host {k : Cpu} {st st' : State} (hg : RGood k st) (hfree : HostFree st)
    (hgood : Good k st') (hcache : st'.cache = st.cache) (hlen : st'.len = st.len)
    (horders : st'.orders = st.orders) (hword : st'.word = st.word) (hring : st'.ring = st.ring)
    (hrun : st'.exitRun = st.exitRun) {op : TlbOp} (hpend : st'.pending = Tlb.merge st.pending op)
    {acts : List Shadow.Act}
    (hseen' : st'.seen = (Shadow.actImages st.shadow acts).reverse ++ st.seen)
    (hleaf : ∀ va d, st.shadow.leafOf va = some d → st'.shadow.leafOf va = some d ∨
      op.Covers va ∨ st'.shadow.dropped = true ∨ st'.shadow.relevelled = true)
    (htab : ∀ va n p, n ≤ ROOT → st.shadow.tableAt va n = some p →
      st'.shadow.tableAt va n = some p ∨ op.Wide ∨ st'.shadow.dropped = true ∨
        st'.shadow.relevelled = true)
    (hlev : st'.shadow.relevelled = false → Lev st.shadow st'.shadow)
    (hdr : st.shadow.dropped = true → st'.shadow.dropped = true)
    (hrl : st.shadow.relevelled = true → st'.shadow.relevelled = true)
    (hops : st'.shadow.relevelled = false → ∃ keep : Prop,
      (¬ op.Wide → st'.shadow.dropped = false → keep) ∧
        OpChains st.len st.shadow st'.shadow keep acts)
    (hprov : ∀ va d, st'.shadow.leafOf va = some d → Sys.Prov st'.hist va d)
    (hlegal : ∀ newer va a pa older, st'.hist = newer ++ Event.access va a pa :: older →
      Sys.Legal older va a pa) : RGood k st' := by
  have ht : st'.toPublish =
      Tlb.merge (readback st.orders) (Sys.owedOf (Tlb.merge st.pending op) st'.shadow) := by
    unfold State.toPublish
    rw [horders, hpend]
  obtain ⟨hw0, hcov, hwide, hvm⟩ := host_wider (readback st.orders) st.pending op hdr hrl
  rw [← ht] at hw0 hcov hwide hvm
  have hw : Wider st.toPublish st'.toPublish := hw0
  have hleaf' : ∀ va d, st.shadow.leafOf va = some d →
      st'.shadow.leafOf va = some d ∨ st'.toPublish.Covers va := fun va d h => by
    rcases hleaf va d h with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (hcov va (Or.inl h))
    · exact Or.inr (hcov va (Or.inr (Or.inl h)))
    · exact Or.inr (hcov va (Or.inr (Or.inr h)))
  have hstop : st.word = Ring.IDLE ∨ st.word = Ring.ANSWERED → st.ring ≠ .parked → False :=
    fun hw' hp => by
      rcases hfree.2 with h1 | h1 | h1
      · exact hp h1
      · rcases hw' with h2 | h2 <;> rw [h2] at h1 <;> exact absurd h1 (by decide)
      · rcases hw' with h2 | h2 <;> rw [h2] at h1 <;> exact absurd h1 (by decide)
  refine ⟨hgood, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, ?_, fun hne => ?_, hprov,
    hlegal⟩
  · rw [hword]
    exact hg.el0 (hring.symm.trans h)
  · rw [hring]
    exact hg.posted (hword.symm.trans h)
  · exfalso
    have hw' := hword.symm.trans h
    refine hstop (Or.inr hw') ?_
    rw [(hg.answered hw').1]
    simp
  · exfalso
    rw [hrun, hring] at h
    rcases h with h | h
    · rw [hfree.1] at h
      cases h
    · refine hstop (Or.inl (hg.el0 h)) ?_
      rw [h]
      simp
  · rw [hcache]
    exact leaves_host hw hleaf' hg.leaves
  · have hrl' : st'.shadow.relevelled = false := by
      cases h : st'.shadow.relevelled
      · rfl
      · exact absurd (hvm h) hne
    have hO : st.toPublish ≠ .vm := fun h => hne (hw.vm h)
    obtain ⟨keep, hk, hch⟩ := hops hrl'
    have hkeep : ¬ st'.toPublish.Wide → keep := fun hnw => by
      refine hk (fun h => hnw (hwide (Or.inl h))) ?_
      cases h : st'.shadow.dropped
      · rfl
      · exact absurd (hwide (Or.inr (Or.inl h))) hnw
    rw [hcache, hseen', hlen]
    refine seen_host hg.good.ipa hw hne hleaf' (hlev hrl') (fun hnw va n p hn h => ?_) hg.walks
      ⟨keep, hkeep, hch⟩ (hg.seen hO)
    rcases htab va n p hn h with h | h | h | h
    · exact h
    · exact absurd (hwide (Or.inl h)) hnw
    · exact absurd (hwide (Or.inr (Or.inl h))) hnw
    · exact absurd (hwide (Or.inr (Or.inr h))) hnw


/-- Every step keeps `RGood`. -/
theorem rgood_step {k : Cpu} {st st' : State} (hg : RGood k st) (hs : Step k st st') :
    RGood k st' := by
  have hgood := good_step hg.good hs
  cases hs with
  | @others c hleav hwalk =>
    refine ⟨hgood, hg.el0, hg.posted, hg.answered, hg.idle, fun e he hs => ?_, fun hne => ?_,
      hg.prov, hg.legal⟩
    · rcases hleav e he with h | h | h
      · exact hg.leaves e h hs
      · exact absurd hs h
      · exact leaves_vm (c := c) (toPublish_vm h) e he hs
    · exact seenOk_cache (fun w hw hs => (hwalk w hw).resolve_right fun h => h hs) (hg.seen hne)
  | own ho =>
    cases ho with
    | @fill pgd va a ms rd s' r hfree _ _ hrd hf hwr =>
      obtain ⟨-, hkept⟩ := inv_fill (memOf st.len rd) pgd va a hg.good.inv hf
      obtain ⟨hcl, hct, hdr, hrl, -, -⟩ := coverage_fill (memOf st.len rd) pgd va a hg.good.inv hf
      have hs' : s' = (Shadow.fill (memOf st.len rd) st.len pgd va a st.shadow).1 := by rw [hf]
      refine rgood_host hg hfree hgood rfl rfl rfl rfl rfl rfl (op := upgradeOp r) rfl
        (acts := Shadow.fillActs (memOf st.len rd) st.len pgd va a st.shadow) rfl ?_ ?_
        (fun h0 p l hp => (hkept p l hp).resolve_right fun h1 => ff_tt h0 h1.1) hdr hrl ?_ ?_
        (Sys.legal_cons (fun _ _ _ h => by cases h) hg.legal)
      · intro va' d h
        rcases hcl va' d h with h | h | h | h
        · exact Or.inl h
        · right
          left
          rw [h]
          exact List.mem_singleton_self _
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
      · intro va' n p hn h
        rcases hct va' n p hn h with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
      · intro h0
        have h0' : (Shadow.fill (memOf st.len rd) st.len pgd va a st.shadow).1.relevelled =
            false := by rw [← hs']; exact h0
        rcases fill_flags hg.good.inv (memOf st.len rd) pgd va a h0' with ⟨e1, e2⟩ | ⟨hw1, hfit⟩
        · refine ⟨True, fun _ _ => trivial, ?_⟩
          show OpChains st.len st.shadow s' True
            (Shadow.fillActs (memOf st.len rd) st.len pgd va a st.shadow)
          rw [hs', e1, e2]
          exact nil_chains hg.good.inv.core
        · refine ⟨_, fun _ hd => hfit (by rw [← hs']; exact hd), ?_⟩
          show OpChains st.len st.shadow s' _
            (Shadow.fillActs (memOf st.len rd) st.len pgd va a st.shadow)
          rw [hs']
          exact fill_chain hg.good.inv (memOf st.len rd) pgd va a hw1 id
      · intro va' d hd
        rcases Shadow.fill_prov rd pgd va a hg.good.inv hf va' d hd with h | ⟨e, hwk, hat⟩
        · exact (hg.prov va' d h).cons id
        · exact ⟨[], st.len, st.mem :: ms, rd, pgd, st.hist, e, rfl, hrd, hwk, hat,
            fun _ h => by cases h⟩
    | @flush b e s' op hfree hc =>
      by_cases he0 : e = 0
      · rw [ite_eq_left he0] at hc
        obtain ⟨-, -, -, hcl, hct, hlev, hdr, hrl, hnone⟩ := Sys.clearAll_host hg.good.inv hc
        refine rgood_host hg hfree hgood rfl rfl rfl rfl rfl rfl (op := op) rfl
          (acts := (Shadow.clearAllStores st.shadow).map .store) (by rw [ite_eq_left he0] <;> rfl)
          hcl hct (fun h0 p l hp => (hlev p l hp).resolve_right fun h1 => ff_tt h0 h1) hdr hrl
          (fun _ => ?_) (fun va d h => ?_) (Sys.legal_cons (fun _ _ _ h => by cases h) hg.legal)
        · obtain ⟨keep, hk, hch⟩ := clearAll_chains hg.good.inv hc
          exact ⟨keep, fun h _ => hk h, hch⟩
        · have h' : s'.leafOf va = some d := h
          rw [hnone] at h'
          cases h'
      · rw [ite_eq_right he0] at hc
        obtain ⟨-, -, -, hcl, hct, hlev, hdr, hrl, hback⟩ :=
          Sys.clearRange_host b e hg.good.inv hc
        refine rgood_host hg hfree hgood rfl rfl rfl rfl rfl rfl (op := op) rfl
          (acts := (Shadow.clearRangeStores b e st.shadow).map .store)
          (by rw [ite_eq_right he0] <;> rfl)
          hcl hct (fun h0 p l hp => (hlev p l hp).resolve_right fun h1 => ff_tt h0 h1) hdr hrl
          (fun _ => ?_) (fun va d h => ?_) (Sys.legal_cons (fun _ _ _ h => by cases h) hg.legal)
        · obtain ⟨keep, hk, hch⟩ := clearRange_chains b e hg.good.inv hc
          exact ⟨keep, fun h _ => hk h, hch⟩
        · have h' : s'.leafOf va = some d := h
          refine (hg.prov va d (hback va d h')).cons ?_
          rintro (h0 | ⟨hbe, hlo, hhi⟩)
          · exact he0 h0
          · obtain ⟨hva, -⟩ := Shadow.State.leafOf_eq_some h'
            have hs' : s' = (Shadow.clearRange b e st.shadow).1 := by rw [hc]
            rw [hs', Shadow.clearRange_clears hg.good.inv hva hbe hlo hhi] at h'
            cases h'
    | @setPgd pgd s' op hfree hc =>
      obtain ⟨-, -, -, hcl, hct, hlev, hdr, hrl, hnone⟩ := Sys.clearAll_host hg.good.inv hc
      refine rgood_host hg hfree hgood rfl rfl rfl rfl rfl rfl (op := op) rfl
        (acts := (Shadow.clearAllStores st.shadow).map .store) rfl
        hcl hct (fun h0 p l hp => (hlev p l hp).resolve_right fun h1 => ff_tt h0 h1) hdr hrl
        (fun _ => ?_) (fun va d h => ?_) (Sys.legal_cons (fun _ _ _ h => by cases h) hg.legal)
      · obtain ⟨keep, hk, hch⟩ := clearAll_chains hg.good.inv hc
        exact ⟨keep, fun h _ => hk h, hch⟩
      · have h' : s'.leafOf va = some d := h
        rw [hnone] at h'
        cases h'
    | @trimCode b e s' op hfree hc =>
      obtain ⟨-, -, -, hcl, hct, hlev, hdr, hrl, hback⟩ := Sys.clearRange_host b e hg.good.inv hc
      refine rgood_host hg hfree hgood rfl rfl rfl rfl rfl rfl (op := op) rfl
        (acts := (Shadow.clearRangeStores b e st.shadow).map .store) rfl
        hcl hct (fun h0 p l hp => (hlev p l hp).resolve_right fun h1 => ff_tt h0 h1) hdr hrl
        (fun _ => ?_) (fun va d h => hg.prov va d (hback va d h)) hg.legal
      obtain ⟨keep, hk, hch⟩ := clearRange_chains b e hg.good.inv hc
      exact ⟨keep, fun h _ => hk h, hch⟩
    | reset len mem _ _ =>
      have hsh := hg.good.inv.1.shape
      exact rgood_fresh k len mem st.shadow.pool st.cache st.hist _
        (hsh.poolSize.trans hg.good.pages)
        (fun q hq => by
          obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hq
          exact hsh.pageSize i hi) hg.legal
    | kernelWrite mem =>
      exact ⟨hgood, hg.el0, hg.posted, hg.answered, hg.idle, hg.leaves, hg.seen, hg.prov, hg.legal⟩
    | @enter c₁ c _ hring _ hfi hstub =>
      have hc₁ : (∀ e ∈ c₁.leaves, SeenLeaf k e →
            (LeafOk st.shadow e ∨ st.toPublish.Hits e) ∧
              (Hw.global e.desc = false ∨ st.toPublish = .vm)) ∧
          ∀ w ∈ c₁.walks, SeenWalk k w →
            (WalkOk st.shadow w ∨ st.toPublish.Wide) ∧
              (Placed st.shadow w ∨ st.toPublish = .vm) := by
        by_cases hv : st.toPublish = .vm
        · -- The flush of the VM takes whatever the CPU held and filled before it.
          exact ⟨leaves_vm hv, fun _ _ _ => by rw [hv]; exact ⟨Or.inr trivial, Or.inr rfl⟩⟩
        · obtain ⟨hl, _, hso⟩ := seen_fills hfi hg.leaves (hg.seen hv)
          refine ⟨hl, fun w hw hs => ?_⟩
          obtain ⟨h1, h2⟩ := seenOk_walks hg.good.ipa hso w hw hs
          exact ⟨h1, Or.inl h2⟩
      have hall := Sys.stub_ok k hg.good.inv hg.good.root hc₁.1 hc₁.2 hstub
      refine ⟨hgood, fun h => ?_, fun h => ?_, fun h => ?_, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩,
        fun e he hs => ⟨Or.inl (hall.1 e he hs).1, Or.inl (hall.1 e he hs).2⟩,
        fun _ => seenOk_single (inv_takePending hg.good.inv).1 hg.good.ipa
          fun w hw hs => ⟨(hall.2 w hw hs).1, fun _ => walkOk_take (hall.2 w hw hs)⟩,
        hg.prov, hg.legal⟩
      · have h' : st.ring = .el0 := h
        rw [hring] at h'
        cases h'
      · have h' := hg.posted h
        rw [hring] at h'
        cases h'
      · have h' := (hg.answered h).1
        rw [hring] at h'
        cases h'
    | @hwFill seen c hfill =>
      have hsame : st.seen = [some st.shadow] → seen = [some st.shadow] :=
        fun h => seenFill_single hfill h
      refine ⟨hgood, hg.el0, hg.posted, fun h => ?_, fun h => ?_, ?_, fun hv => ?_, hg.prov,
        hg.legal⟩
      · obtain ⟨h1, h2, h3, h4, h5⟩ := hg.answered h
        exact ⟨h1, h2, h3, h4, hsame h5⟩
      · obtain ⟨h1, h2, h3, h4, h5⟩ := hg.idle h
        exact ⟨h1, h2, h3, h4, hsame h5⟩
      · by_cases hv : st.toPublish = .vm
        · exact leaves_vm hv
        · exact (seen_fill hg.leaves (hg.seen hv) hfill).1
      · exact (seen_fill hg.leaves (hg.seen hv) hfill).2
    | exit _ =>
      refine ⟨hgood, hg.el0, hg.posted, hg.answered, fun h => hg.idle (Or.inr ?_), hg.leaves,
        hg.seen, hg.prov, hg.legal⟩
      rcases h with h | h
      · cases h
      · exact h
    | @access pool va d a hrun hv hf hal =>
      refine ⟨hgood, hg.el0, hg.posted, hg.answered, hg.idle, hg.leaves, hg.seen,
        fun va' d' h => (hg.prov va' d' h).cons id, ?_⟩
      intro newer va' a' pa older hh
      rcases Sys.cons_split hh with ⟨-, he, hold⟩ | ⟨n', -, hh'⟩
      · injection he with h1 h2 h3
        subst h1 h2 h3 hold
        obtain ⟨mid, len, ms, rd, pgd, oldest, e, hh2, hrd, hwk, hat, hnt⟩ :=
          hg.prov _ _ (hg.fetch hrun hv hf)
        exact ⟨mid, len, ms, rd, pgd, oldest, e, hh2, hrd, hwk, (l1_rights len e d a hat hal).2,
          (l1_inside len e d hat).1.symm, hnt⟩
      · exact hg.legal n' va' a' pa older hh'
    | startRing _ _ _ _ =>
      exact ⟨hgood, hg.el0, hg.posted, hg.answered, hg.idle, hg.leaves, hg.seen, hg.prov, hg.legal⟩
    | @hand w _ _ hrun hstep hvm =>
      have hne : st.toPublish ≠ .vm := fun h => by rw [h] at hvm; cases hvm
      have hw1 := (hand_eq hstep).2
      refine ⟨hgood, (fun h => by cases h), (fun _ => rfl), fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩,
        fun h => ?_, (pub_ok hg hne).1, fun _ => (pub_ok hg hne).2, hg.prov, hg.legal⟩
      rcases h with h | h
      · have h' : st.exitRun = true := h
        rw [hrun] at h'
        cases h'
      · cases h
    | @answer w _ hrun hstep hvm =>
      have hne : st.toPublish ≠ .vm := fun h => by rw [h] at hvm; cases hvm
      obtain ⟨hw0, hw1⟩ := answer_eq hstep
      have hst := hg.posted hw0
      refine ⟨hgood, fun h => ?_, fun h => ?_, fun _ => ⟨hst, rfl, rfl, rfl, rfl⟩, fun h => ?_,
        (pub_ok hg hne).1, fun _ => (pub_ok hg hne).2, hg.prov, hg.legal⟩
      · have h' : st.ring = .el0 := h
        rw [hst] at h'
        cases h'
      · have h' : w = Ring.POSTED := h
        rw [hw1] at h'
        exact absurd h' (by decide)
      · rcases h with h | h
        · have h' : st.exitRun = true := h
          rw [hrun] at h'
          cases h'
        · have h' : st.ring = .el0 := h
          rw [hst] at h'
          cases h'
    | answerLost _ hrun hw hvm =>
      have hne : st.toPublish ≠ .vm := fun h => by rw [h] at hvm; cases hvm
      have hnel : st.ring ≠ .el0 := fun h => by
        have := (hg.el0 h).symm.trans hw
        exact absurd this (by decide)
      refine ⟨hgood, fun h => absurd h hnel, fun h => ?_, fun h => ?_, fun h => ?_,
        (pub_ok hg hne).1, fun _ => (pub_ok hg hne).2, hg.prov, hg.legal⟩
      · have h' : st.word = Ring.POSTED := h
        rw [hw] at h'
        exact absurd h' (by decide)
      · have h' : st.word = Ring.ANSWERED := h
        rw [hw] at h'
        exact absurd h' (by decide)
      · rcases h with h | h
        · have h' : st.exitRun = true := h
          rw [hrun] at h'
          cases h'
        · exact absurd h hnel
    | publishVm _ _ hvm =>
      have hv : st.toPublish = .vm := words_vm.mp hvm
      obtain ⟨hr0, he0⟩ := hg.good.quiet (owes_of_toPublish hv)
      have hv' : st.publish.toPublish = .vm := by rw [publish_toPublish, hv]; rfl
      refine ⟨hgood, hg.el0, hg.posted, fun h => ?_, fun h => ?_, leaves_vm hv',
        fun h => absurd hv' h, hg.prov, hg.legal⟩
      · exact absurd ((hg.answered h).1.symm.trans hr0) (by decide)
      · rcases h with h | h
        · exact absurd (he0.symm.trans h) (by decide)
        · exact absurd (hr0.symm.trans h) (by decide)
    | @takeResume w c hring htake hstub =>
      obtain ⟨hw0, hw1⟩ := take_eq htake
      obtain ⟨-, hp, hd, hr, hseen⟩ := hg.answered hw0
      have ht : st.toPublish = readback st.orders := toPublish_quiet hp hd hr
      have hwr : Tlb.words (readback st.orders) = Tlb.words st.orders :=
        (words_round_trip.1 st.orders []).2.2.1
      have hrun' : StubRun k st.shadow (Stub.entry (Tlb.words (readback st.orders)) k.asid)
          st.cache c := by
        rw [hwr]
        exact hstub
      have hl := hg.leaves
      have hwk := hg.walks
      rw [ht] at hl hwk
      have hall := Sys.stub_ok k hg.good.inv hg.good.root hl hwk hrun'
      refine ⟨hgood, fun _ => hw1, fun h => ?_, fun h => ?_, fun _ => ⟨hp, hd, hr, rfl, hseen⟩,
        fun e he hs => ⟨Or.inl (hall.1 e he hs).1, Or.inl (hall.1 e he hs).2⟩, fun _ => ?_,
        hg.prov, hg.legal⟩
      · have h' : w = Ring.POSTED := h
        rw [hw1] at h'
        exact absurd h' (by decide)
      · have h' : w = Ring.ANSWERED := h
        rw [hw1] at h'
        exact absurd h' (by decide)
      · show SeenOk k st.len st.shadow _ c st.seen
        rw [hseen]
        exact seenOk_single hg.good.inv hg.good.ipa
          fun w hw hs => ⟨(hall.2 w hw hs).1, fun _ => hall.2 w hw hs⟩
    | @post w hring hstep =>
      have hw1 := (post_eq hstep).2
      have hrun : st.exitRun = false := (hg.good.ringMode (by rw [hring]; simp)).2
      refine ⟨hgood, (fun h => by cases h), (fun _ => rfl), fun h => ?_, fun h => ?_, hg.leaves,
        hg.seen, hg.prov, hg.legal⟩
      · have h' : w = Ring.ANSWERED := h
        rw [hw1] at h'
        exact absurd h' (by decide)
      · rcases h with h | h
        · have h' : st.exitRun = true := h
          rw [hrun] at h'
          cases h'
        · cases h
    | @withdraw w a hstep =>
      obtain ⟨hw0, hw1⟩ := withdraw_eq hstep
      refine ⟨hgood, fun h => ?_, fun h => ?_, fun h => ?_, hg.idle, hg.leaves, hg.seen, hg.prov,
        hg.legal⟩
      · exact absurd ((hg.el0 h).symm.trans hw0) (by decide)
      · have h' : w = Ring.POSTED := h
        rw [hw1] at h'
        exact absurd h' (by decide)
      · have h' : w = Ring.ANSWERED := h
        rw [hw1] at h'
        exact absurd h' (by decide)
    | park hring hw =>
      have hrun : st.exitRun = false := (hg.good.ringMode (by rw [hring]; simp)).2
      refine ⟨hgood, (fun h => by cases h), fun h => ?_, fun h => ?_, fun h => ?_, hg.leaves,
        hg.seen, hg.prov, hg.legal⟩
      · have h' : st.word = Ring.POSTED := h
        rw [hw] at h'
        exact absurd h' (by decide)
      · have h' : st.word = Ring.ANSWERED := h
        rw [hw] at h'
        exact absurd h' (by decide)
      · rcases h with h | h
        · have h' : st.exitRun = true := h
          rw [hrun] at h'
          cases h'
        · cases h
    | reclaimStop _ _ _ _ =>
      exact ⟨hgood, (fun _ => rfl), (fun h => absurd h idle_ne_posted),
        (fun h => absurd h idle_ne_answered), hg.idle, hg.leaves, hg.seen, hg.prov, hg.legal⟩

/-- Every reachable state keeps `RGood`. -/
theorem reach_rgood {k : Cpu} {st : State} (h : Reach k st) : RGood k st := by
  induction h with
  | init len mem old c hsize hrows =>
    exact rgood_fresh k len mem old c [] _ hsize hrows (fun newer _ _ _ _ hh => by simp at hh)
  | step _ hs ih => exact rgood_step ih hs


/-! What a CPU adds to the cache the lane's CPUs share. -/

/-- A fill from an image of `seen` adds entries of the CPU's own ASID and no global leaf. -/
theorem seenFill_own {k : Cpu} {len : Word} {s : Shadow.State} {O : TlbOp}
    {seen seen' : List (Option Shadow.State)} {c c' : Hw.Cache}
    (hseen : SeenOk k len s O c seen) (hf : SeenFill k seen c seen' c') :
    (∀ e ∈ c'.leaves, e ∈ c.leaves ∨ (e.asid = k.asid ∧ Hw.global e.desc = false)) ∧
    (∀ w ∈ c'.walks, w ∈ c.walks ∨ w.asid = k.asid) := by
  obtain ⟨M, hch, hrun, -⟩ := hseen
  cases hf with
  | @mk newer older img pool _ _ hv hfill =>
  obtain ⟨Mi, ⟨hish, m, hmc, hmi, hsame, -⟩, ⟨-, hmipa, -, hmiw⟩, -, -⟩ :=
    Chain.floor (Grows.refl _) (fun _ _ _ h₁ h₂ => h₁.trans h₂) hch hrun newer rfl
  have hroot : k.root &&& Hw.ADDR = m.poolIpa := by rw [hsame.1, hmipa]; exact k.root_addr
  exact ⟨(img_fill_placed k hmc hish hmi hroot hv hfill
    (fun w hw hs => (hsame.placed w).mpr (hmiw w hw hs).1)).2, Sys.fill_walks_own hfill⟩

theorem seenFills_own {k : Cpu} {len : Word} {s : Shadow.State} {O : TlbOp}
    {seen : List (Option Shadow.State)} {c c' : Hw.Cache} (hf : SeenFills k seen c c') :
    (∀ e ∈ c.leaves, SeenLeaf k e →
      (LeafOk s e ∨ O.Hits e) ∧ (Hw.global e.desc = false ∨ O = .vm)) →
    SeenOk k len s O c seen →
    (∀ e ∈ c'.leaves, e ∈ c.leaves ∨ (e.asid = k.asid ∧ Hw.global e.desc = false)) ∧
    (∀ w ∈ c'.walks, w ∈ c.walks ∨ w.asid = k.asid) := by
  induction hf with
  | done => exact fun _ _ => ⟨fun e he => Or.inl he, fun w hw => Or.inl hw⟩
  | fill h1 _ ih =>
    intro hl hs
    obtain ⟨hl', hs'⟩ := seen_fill hl hs h1
    obtain ⟨o1, o2⟩ := seenFill_own hs h1
    obtain ⟨i1, i2⟩ := ih hl' hs'
    refine ⟨fun e he => ?_, fun w hw => ?_⟩
    · rcases i1 e he with h | h
      · exact o1 e h
      · exact Or.inr h
    · rcases i2 w hw with h | h
      · exact o2 w h
      · exact Or.inr h

/-- A CPU's own step adds walk entries of its own ASID only, whatever the cache holds. -/
theorem own_walks {k : Cpu} {st st' : State} (hs : Own k st st') :
    ∀ w ∈ st'.cache.walks, w ∈ st.cache.walks ∨ w.asid = k.asid := by
  have stub : ∀ {s : Shadow.State} {ops : List Tlbi} {c c' : Hw.Cache}, StubRun k s ops c c' →
      ∀ w ∈ c'.walks, w ∈ c.walks ∨ w.asid = k.asid := by
    intro s ops c c' hr
    induction hr with
    | nil pool _ hf => exact Sys.fill_walks_own hf
    | @cons op ops c c₁ c' pool _ hf _ ih =>
      intro w hw
      rcases ih w hw with h | h
      · exact Sys.fill_walks_own hf w ((Hw.apply_sub op c₁).2 w h)
      · exact Or.inr h
  have fill : ∀ {seen seen' : List (Option Shadow.State)} {c c' : Hw.Cache},
      SeenFill k seen c seen' c' → ∀ w ∈ c'.walks, w ∈ c.walks ∨ w.asid = k.asid := by
    intro _ _ _ _ hf
    cases hf with
    | mk _ hfill => exact Sys.fill_walks_own hfill
  have fills : ∀ {seen : List (Option Shadow.State)} {c c' : Hw.Cache},
      SeenFills k seen c c' → ∀ w ∈ c'.walks, w ∈ c.walks ∨ w.asid = k.asid := by
    intro _ _ _ hf
    induction hf with
    | done => exact fun w hw => Or.inl hw
    | fill h1 _ ih =>
      intro w hw
      rcases ih w hw with h | h
      · exact fill h1 w h
      · exact Or.inr h
  cases hs with
  | enter _ _ _ hfi hstub =>
    intro w hw
    rcases stub hstub w hw with h | h
    · exact fills hfi w h
    · exact Or.inr h
  | hwFill hfill => exact fill hfill
  | takeResume _ _ hstub => exact stub hstub
  | _ => exact fun w hw => Or.inl hw

/-! While a flush of the VM is owed.

The host then writes nothing but zeros into the pool (`owing_zeroed`), so there is one shadow state
`s0`, the shadow when the flush became owed, such that each pool word is `s0`'s word there or 0, in
each image made since, and every walk entry the CPU could start below links a page with the level
the walk expects in `s0`; the older images still in `seen` form runs whose states have levels of
`s0`'s, as they did before. So a walk in that window meets on each page the kind of words its level
has in `s0`, and is harmless for the same reason as outside the window.

`s0` is, for a fill that re-levels the pool, the shadow before that fill; for a reset or a remap,
the shadow before it, or, when a flush was owed already, that window's own `s0`; for a CPU of a lane
just opened, its new shadow. A second re-level cannot come in the window, since no fill does. -/

/-- `s0` (over a memory of `len0` bytes) is the state the CPU's walks meet, for cache `c`: it holds
the shadow's invariant, every pool word is its word or 0, and the images of `seen` form runs over it
(`SeenOk` with every entry about to be flushed), in which every walk entry of `c` a walk could start
below links a page with its level. -/
structure Base (k : Cpu) (st : State) (c : Hw.Cache) (len0 : Word) (s0 : Shadow.State) :
    Prop where
  inv : Shadow.Inv len0 s0
  ipa : s0.poolIpa = k.poolIpa
  words : Shadow.Zeroed st.shadow s0
  seen : SeenOk k len0 s0 .vm c st.seen

/-- While the CPU owes a flush of the VM, its walks meet one such state. -/
def Based (k : Cpu) (st : State) (c : Hw.Cache) : Prop :=
  OwesVm st → ∃ len0 s0, Base k st c len0 s0

/-- Every walk entry a walk could start below links a page of `s0` with its level. -/
theorem Base.placed {k : Cpu} {st : State} {c : Hw.Cache} {len0 : Word} {s0 : Shadow.State}
    (h : Base k st c len0 s0) : ∀ w ∈ c.walks, SeenWalk k w → Placed s0 w :=
  fun w hw hs => (seenOk_walks h.ipa h.seen w hw hs).2

theorem Base.root {k : Cpu} {st : State} {c : Hw.Cache} {len0 : Word} {s0 : Shadow.State}
    (h : Base k st c len0 s0) : k.root &&& Hw.ADDR = s0.poolIpa := by
  rw [h.ipa]; exact k.root_addr

/-- Runs that hold for some operation owed hold for a flush of the VM. -/
theorem seenOk_vm {k : Cpu} {len : Word} {s : Shadow.State} {O : TlbOp} {c : Hw.Cache}
    {seen : List (Option Shadow.State)} (h : SeenOk k len s O c seen) :
    SeenOk k len s .vm c seen := by
  obtain ⟨M, hch, hrun, hg⟩ := h
  have hR : ∀ R, RunOk k len s O c R → RunOk k len s .vm c R :=
    fun R ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, ⟨h3.1, fun h => absurd trivial h⟩,
      fun w hw hs => ⟨(h4 w hw hs).1, fun h => absurd trivial h⟩⟩
  refine ⟨M, hch.mono (fun M u ⟨hu, m, hmc, hmi, hms, _⟩ => ⟨hu, m, hmc, hmi, hms,
    fun h => absurd trivial h⟩) hR (fun _ _ h => ⟨h.1, fun h' => absurd trivial h'⟩), hR M hrun,
    ⟨hg.1, fun h => absurd trivial h⟩⟩

/-- Every reachable state has such a state: while no flush of the VM is owed, the shadow itself. -/
theorem base_of {k : Cpu} {st : State} (hg : RGood k st) {c : Hw.Cache} (hb : Based k st c)
    (hc : ∀ w ∈ c.walks, SeenWalk k w → w ∈ st.cache.walks) : ∃ len0 s0, Base k st c len0 s0 := by
  by_cases hv : OwesVm st
  · exact hb hv
  · exact ⟨st.len, st.shadow, hg.good.inv, hg.good.ipa, Shadow.Zeroed.refl _,
      seenOk_cache hc (seenOk_vm (hg.seen fun h => hv (owes_of_toPublish h)))⟩

/-- The images of stores of zeros over a pool that is `s0`'s with words zeroed come in front of
runs over `s0`. -/
theorem seen_zeros {k : Cpu} {len0 : Word} {s0 u : Shadow.State} {c : Hw.Cache}
    {seen : List (Option Shadow.State)} (hinv : Shadow.Inv len0 s0) (hipa : s0.poolIpa = k.poolIpa)
    (hu : u.Shape) (hz : Shadow.Zeroed u s0) {l : List Shadow.Store} (hl : ∀ st ∈ l, st.value = 0)
    (h : SeenOk k len0 s0 .vm c seen) :
    SeenOk k len0 s0 .vm c (images u (l.map .store) ++ seen) := by
  have hw := seenOk_walks hipa h
  obtain ⟨M, hch, hrun, hg⟩ := h
  refine ⟨s0, chain_stores l u seen (fun n _ _ => ⟨Shadow.apply_shape hu _, s0, hinv.core,
      Shadow.Zeroed.inert ((Shadow.zeroed_of_zeros hu fun st h =>
        hl st (List.mem_of_mem_take h)).trans hz), Same.refl s0, fun h => absurd trivial h⟩)
      (.split hrun hrun.2.2.1 hg hch),
    ⟨hinv.core, hipa, Grows.refl _ s0, fun w hw' hs => ⟨(hw w hw' hs).2,
      fun h => absurd trivial h⟩⟩, Grows.refl _ s0⟩

theorem oldPool_shape {k : Cpu} {st : State} (hg : Good k st) :
    (oldPool k st.shadow.pool).Shape := by
  have hsh := hg.inv.1.shape
  unfold oldPool Shadow.new
  exact ⟨k.pages_gt, hsh.poolSize.trans hg.pages, hsh.pageSize, k.ipa_aligned, k.ipa_end,
    by simp [Shadow.LEVELS], by simp [Shadow.LEVELS], Nat.one_pos,
    by have := k.pages_gt; show 1 ≤ k.pages; omega⟩

/-- A step into, or inside, the window keeps `s0`: it is a walk, or it leaves the cache and zeroes
pool words at most. -/
theorem base_step {k : Cpu} {st st' : State} (hg : RGood k st) (hs : Own k st st')
    (hv : OwesVm st') :
    (st'.cache = st.cache ∧ ∀ c len0 s0, Base k st c len0 s0 → Base k st' c len0 s0) ∨
      ∃ seen c, SeenFill k st.seen st.cache seen c ∧ st' = { st with cache := c, seen } := by
  have hsh := hg.good.inv.1.shape
  -- A step that publishes orders without a flush of the VM, or runs the orders, owes none.
  have nov : ∀ {st₂ : State}, st₂.pending = .none → st₂.shadow.relevelled = false →
      (Tlb.words st₂.orders).vmFlush = false → ¬ OwesVm st₂ := by
    rintro st₂ h1 h2 h3 (h | h | h)
    · rw [h1] at h; cases h
    · rw [h2] at h; cases h
    · rw [h3] at h; cases h
  have zeros : ∀ {st₂ : State} {u : Shadow.State} (l : List Shadow.Store), u.Shape →
      Shadow.Zeroed u st.shadow → (∀ x ∈ l, x.value = 0) → Shadow.Zeroed st₂.shadow st.shadow →
      st₂.seen = images u (l.map .store) ++ st.seen →
      ∀ c len0 s0, Base k st c len0 s0 → Base k st₂ c len0 s0 := by
    intro st₂ u l hu huz hl hz hseen c len0 s0 hb
    refine ⟨hb.inv, hb.ipa, hz.trans hb.words, ?_⟩
    rw [hseen]
    exact seen_zeros hb.inv hb.ipa hu (huz.trans hb.words) hl hb.seen
  cases hs with
  | @fill pgd va a ms rd s' r hfree hn _ _ hf _ =>
    left
    refine ⟨rfl, ?_⟩
    have hs' : s' = (Shadow.fill (memOf st.len rd) st.len pgd va a st.shadow).1 := by rw [hf]
    rcases fill_acts_cases (memOf st.len rd) st.len pgd va a st.shadow with
      ⟨e1, e2⟩ | ⟨-, e1, e2⟩ | ⟨hrel, -⟩
    · refine zeros [] hsh (Shadow.Zeroed.refl _) (fun _ h => nomatch h) ?_ ?_
      · show Shadow.Zeroed s' st.shadow
        rw [hs', e1]
        exact Shadow.Zeroed.refl _
      · show images st.shadow (Shadow.fillActs (memOf st.len rd) st.len pgd va a st.shadow) ++
          st.seen = _
        rw [e2]
        rfl
    · refine zeros _ hsh (Shadow.Zeroed.refl _) (Shadow.preStores_zero st.shadow va) ?_ ?_
      · show Shadow.Zeroed s' st.shadow
        rw [hs']
        exact (Shadow.fill_relevels hg.good.inv (memOf st.len rd) pgd va a
          (by rw [e1])).2.2.2.2.1
      · show images st.shadow (Shadow.fillActs (memOf st.len rd) st.len pgd va a st.shadow) ++
          st.seen = _
        rw [e2]
    · -- A fill that does not re-level owes no flush of the VM.
      exfalso
      have hkeep := (Shadow.fill_keeps hg.good.inv (memOf st.len rd) pgd va a
        (by rw [Shadow.would_relevel_eq hsh]; exact hrel)).2.1
      rw [← hs'] at hkeep
      rcases hv with h | h | h
      · exact merge_ne_vm (fun e => hn (Or.inl e)) (upgradeOp_ne_vm r) h
      · exact hn (Or.inr (Or.inl (hkeep.symm.trans h)))
      · exact hn (Or.inr (Or.inr h))
  | @flush b e s' op _ hc =>
    left
    refine ⟨rfl, ?_⟩
    by_cases he : e = 0
    · rw [ite_eq_left he] at hc
      exact zeros _ hsh (Shadow.Zeroed.refl _) (Shadow.clearAllStores_zero st.shadow)
        (zeroed_clearAll hg.good.inv hc) (by rw [ite_eq_left he] <;> rfl)
    · rw [ite_eq_right he] at hc
      exact zeros _ hsh (Shadow.Zeroed.refl _) (Shadow.clearRangeStores_spec b e st.shadow).2
        (zeroed_clearRange hg.good.inv hc) (by rw [ite_eq_right he] <;> rfl)
  | setPgd _ hc =>
    exact Or.inl ⟨rfl, zeros _ hsh (Shadow.Zeroed.refl _) (Shadow.clearAllStores_zero st.shadow)
      (zeroed_clearAll hg.good.inv hc) rfl⟩
  | @trimCode b e s' op _ hc =>
    exact Or.inl ⟨rfl, zeros _ hsh (Shadow.Zeroed.refl _)
      (Shadow.clearRangeStores_spec b e st.shadow).2 (zeroed_clearRange hg.good.inv hc) rfl⟩
  | reset =>
    have hsame := oldPool_same hg.good
    exact Or.inl ⟨rfl, zeros _ (oldPool_shape hg.good) (Shadow.SamePool.zeroed hsame)
      (Shadow.zeroStores_zero 0) ((zeroed_zero _ 0).trans (Shadow.SamePool.zeroed hsame)) rfl⟩
  | hwFill hfill => exact Or.inr ⟨_, _, hfill, rfl⟩
  | enter => exact absurd hv (nov rfl rfl rfl)
  | hand _ _ _ _ hvm => exact absurd hv (nov rfl rfl hvm)
  | answer _ _ _ hvm => exact absurd hv (nov rfl rfl hvm)
  | answerLost _ _ _ hvm => exact absurd hv (nov rfl rfl hvm)
  | takeResume hring _ _ =>
    exfalso
    have hv' : OwesVm st := by
      rcases hv with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · cases h
    have := (hg.good.quiet hv').1
    rw [hring] at this
    cases this
  | publishVm =>
    exact Or.inl ⟨rfl, fun c len0 s0 hb => ⟨hb.inv, hb.ipa,
      ⟨hb.words.1, hb.words.2.1, hb.words.2.2⟩, hb.seen⟩⟩
  | _ => exact Or.inl ⟨rfl, fun c len0 s0 hb => ⟨hb.inv, hb.ipa, hb.words, hb.seen⟩⟩

/-- The barrier floor of a walk does not depend on what it caches. -/
theorem seenFill_none {k : Cpu} {seen seen' : List (Option Shadow.State)} {c c' c₀ : Hw.Cache}
    (hf : SeenFill k seen c seen' c') : SeenFill k seen c₀ seen' c₀ := by
  cases hf with
  | mk hv _ => exact .mk hv .refl

/-- A walk keeps `s0`. -/
theorem base_fill {k : Cpu} {st : State} {c c' c₂ : Hw.Cache} {seen : List (Option Shadow.State)}
    {len0 : Word} {s0 : Shadow.State} (hb : Base k st c len0 s0)
    (hf : SeenFill k st.seen c seen c') : Base k { st with cache := c₂, seen } c' len0 s0 :=
  ⟨hb.inv, hb.ipa, hb.words, (seen_fill (leaves_vm rfl) hb.seen hf).2⟩

/-- A CPU's own step keeps `Based`, for the cache as it is. -/
theorem based_step {k : Cpu} {st st' : State} (hg : RGood k st) (hs : Own k st st')
    (hb : Based k st st.cache) : Based k st' st'.cache := by
  intro hv
  obtain ⟨len0, s0, h⟩ := base_of hg hb fun _ h _ => h
  rcases base_step hg hs hv with ⟨hc, h1⟩ | ⟨seen, c, hf, rfl⟩
  · rw [hc]
    exact ⟨len0, s0, h1 _ _ _ h⟩
  · exact ⟨len0, s0, base_fill h hf⟩

/-- A CPU's own step keeps `Based` for an empty cache: its images form runs over `s0`, whatever
walk entries there are. -/
theorem based_step_empty {k : Cpu} {st st' : State} (hg : RGood k st) (hs : Own k st st')
    (hb : Based k st Hw.Cache.empty) : Based k st' Hw.Cache.empty := by
  intro hv
  obtain ⟨len0, s0, h⟩ := base_of hg hb fun w h _ => by simp [Hw.Cache.empty] at h
  rcases base_step hg hs hv with ⟨-, h1⟩ | ⟨seen, c, hf, rfl⟩
  · exact ⟨len0, s0, h1 _ _ _ h⟩
  · exact ⟨len0, s0, base_fill h (seenFill_none hf)⟩

/-- What a CPU's own step adds to the cache the lane's CPUs share, in either mode, with a flush of
the VM owed or not: entries of its own ASID and no global leaf entry. Every walk it makes, on either
vCPU, starts at its root or below a walk entry that links a page with the level the walk expects
there, in the shadow, or, while a flush of the VM is owed, in the state `s0` of `Based`; and every
image it may read is that state's pool with words zeroed, or an older image of the same runs. -/
theorem own_new {k : Cpu} {st st' : State} (hg : RGood k st) (hb : Based k st st.cache)
    (hs : Own k st st') :
    (∀ e ∈ st'.cache.leaves, e ∈ st.cache.leaves ∨ (e.asid = k.asid ∧ Hw.global e.desc = false)) ∧
    (∀ w ∈ st'.cache.walks, w ∈ st.cache.walks ∨ w.asid = k.asid) := by
  refine ⟨?_, own_walks hs⟩
  obtain ⟨len0, s0, h⟩ := base_of hg hb fun _ h _ => h
  cases hs with
  | @enter c₁ c _ _ _ hfi hstub =>
    obtain ⟨o1, -⟩ := seenFills_own hfi (leaves_vm rfl) h.seen
    obtain ⟨-, _, hso⟩ := seen_fills hfi (leaves_vm rfl) h.seen
    obtain ⟨s1, -⟩ := stub_own k h.inv.core hg.good.inv.1.shape h.words.inert h.root hstub
      (fun w hw hs => (seenOk_walks h.ipa hso w hw hs).2)
    intro e he
    rcases s1 e he with h' | h'
    · exact o1 e h'
    · exact Or.inr h'
  | hwFill hfill => exact (seenFill_own h.seen hfill).1
  | takeResume _ _ hstub =>
    exact (stub_own k h.inv.core hg.good.inv.1.shape h.words.inert h.root hstub h.placed).1
  | _ => exact fun e he => Or.inl he

/-- While a CPU owes a flush of the VM with both vCPUs stopped, a step that keeps both stopped
keeps the flush owed. -/
theorem owing_step {k : Cpu} {st st' : State} (hg : Good k st) (hv : OwesVm st)
    (hs : Step k st st') (hrun : st'.exitRun = false) (hring : st'.ring = .parked) :
    OwesVm st' := by
  have hpub := toPublish_vm hv
  obtain ⟨hr0, he0⟩ := hg.quiet hv
  have host : ∀ {s' : Shadow.State} {op : TlbOp},
      (st.shadow.relevelled = true → s'.relevelled = true) →
      OwesVm { st with shadow := s', pending := Tlb.merge st.pending op } := fun hrl => by
    rcases hv with h | h | h
    · exact Or.inl (vm_merge (Or.inl h))
    · exact Or.inr (Or.inl (hrl h))
    · exact Or.inr (Or.inr h)
  cases hs with
  | others _ _ => exact hv
  | own ho =>
    cases ho with
    | @fill pgd va a ms rd s' r _ _ _ _ hf _ =>
      exact host (coverage_fill (memOf st.len rd) pgd va a hg.inv hf).2.2.2.1
    | @flush b e s' op _ hc =>
      by_cases he : e = 0
      · rw [ite_eq_left he] at hc
        exact host (Sys.clearAll_host hg.inv hc).2.2.2.2.2.2.2.1
      · rw [ite_eq_right he] at hc
        exact host (Sys.clearRange_host b e hg.inv hc).2.2.2.2.2.2.2.1
    | @setPgd pgd s' op _ hc => exact host (Sys.clearAll_host hg.inv hc).2.2.2.2.2.2.2.1
    | @trimCode b e s' op _ hc => exact host (Sys.clearRange_host b e hg.inv hc).2.2.2.2.2.2.2.1
    | reset => exact Or.inl rfl
    | kernelWrite => exact hv
    | enter => cases hrun
    | hwFill => exact hv
    | exit => exact hv
    | access => exact hv
    | startRing => exact hv
    | hand _ _ _ _ hvm =>
      rw [hpub] at hvm
      cases hvm
    | answer _ _ _ hvm =>
      rw [hpub] at hvm
      cases hvm
    | answerLost _ _ _ hvm =>
      rw [hpub] at hvm
      cases hvm
    | publishVm _ _ hvm => exact Or.inr (Or.inr hvm)
    | takeResume h =>
      rw [hr0] at h
      cases h
    | post h =>
      rw [hr0] at h
      cases h
    | withdraw => exact hv
    | park h =>
      rw [hr0] at h
      cases h
    | reclaimStop => exact hv

end RSys

end Wall
