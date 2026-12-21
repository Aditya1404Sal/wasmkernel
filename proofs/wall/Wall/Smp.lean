-- SPDX-License-Identifier: MIT
-- Copyright (C) 2026 unkernel contributors

import Wall.RingGood

/-!
The lane's CPUs together, in exit mode and in ring mode: they share the kernel's memory and one
cache of TLB and walk-cache entries (`Wall/Hw.lean` takes one cache for every PE and vCPU of the
VM), and each has its own shadow, pending operation, two vCPUs, ring word, published orders, the
pool images its walks may read, and history.

A step is one CPU's own step (`RSys.Own`) on its view of the lane; the EL1 half's walks through
TTBR1, which add only entries no user address matches, and the leaving of any entry; or a remap,
which makes every CPU again over another memory. Each CPU's view of every reachable lane state is a
state the two-vCPU model reaches (`reach_view`): the other CPUs' steps are, for it, writes to the
memory and the `others` step of `RSys.Step`, since a CPU adds only entries of its own ASID and no
global leaf, on either vCPU (`RSys.own_new`), and no two CPUs share an ASID (`l2_asids`; a CPU's two
vCPUs share its ASID). So every layer-3 theorem about one CPU holds for each CPU of the lane.

A lane just opened may find anything in the TLBs and walk caches. A walk below such a walk entry may
cache anything, a global leaf too; but every CPU then owes its first flush of the VM, no EL0 runs,
and the first of those flushes empties the caches of every CPU (`Ok`). From then on each CPU's walks
are harmless (`Flushed.based`).
-/

namespace Wall.Smp

open Sys (Cpu Event)

/-- The lane's CPUs: CPU `i` of `n`, each with its own pool. -/
structure Cpus where
  n : Nat
  k : Fin n → Cpu
  cpus_eq : ∀ i, (k i).cpus = n
  cpu_eq : ∀ i, (k i).cpu = i.val

/-- One CPU's part of the lane: all of `RSys.State` but the memory's length and contents and the
cache. -/
structure Local where
  pgd : Option Word
  shadow : Shadow.State
  pending : TlbOp
  hist : List Event
  mode : RSys.Mode
  word : Word
  exitRun : Bool
  ring : RSys.RingAt
  orders : TlbOp
  seen : List (Option Shadow.State)

def Local.of (st : RSys.State) : Local :=
  ⟨st.pgd, st.shadow, st.pending, st.hist, st.mode, st.word, st.exitRun, st.ring, st.orders,
    st.seen⟩

/-- The lane: the memory's length and contents, the cache, and each CPU's part. -/
structure State (n : Nat) where
  len : Word
  mem : Word → Word
  cache : Hw.Cache
  cpu : Fin n → Local

/-- CPU `i`'s view: the two-vCPU model's state. -/
def State.view {n : Nat} (L : State n) (i : Fin n) : RSys.State :=
  { len := L.len, mem := L.mem, pgd := (L.cpu i).pgd, shadow := (L.cpu i).shadow,
    pending := (L.cpu i).pending, cache := L.cache, hist := (L.cpu i).hist, mode := (L.cpu i).mode,
    word := (L.cpu i).word, exitRun := (L.cpu i).exitRun, ring := (L.cpu i).ring,
    orders := (L.cpu i).orders, seen := (L.cpu i).seen }

/-- The lane after CPU `i`'s step to `st`: its memory and cache, and `st`'s part for CPU `i`. -/
def State.set {n : Nat} (L : State n) (i : Fin n) (st : RSys.State) : State n :=
  { len := L.len, mem := st.mem, cache := st.cache,
    cpu := fun j => if j = i then Local.of st else L.cpu j }

/-- The lane just opened (`Lane::open`): every CPU just made over any old words in its pool, in exit
mode with its ring vCPU parked, with anything in the TLBs and walk caches. Its walks read the pool
with the root zeroed: a new lane's pools are pages of zeros, so the root was zeros before too. -/
def fresh (K : Cpus) (len : Word) (mem : Word → Word) (c : Hw.Cache)
    (old : Fin K.n → Array (Array Word)) : State K.n :=
  { len, mem, cache := c,
    cpu := fun i => Local.of (RSys.State.fresh (K.k i) len mem (old i) c []
      [some ((RSys.oldPool (K.k i) (old i)).zero 0)]) }

/-- The lane after a remap (`Lane::remap`, which needs every CPU gone): another memory, and every
CPU made again over its pool, the cache as it was. Each CPU's walks may still read every image of
its pool they could before the remap (`RSys.State.reseen`). -/
def State.remap (K : Cpus) (L : State K.n) (len : Word) (mem : Word → Word) : State K.n :=
  { len, mem, cache := L.cache,
    cpu := fun i => Local.of (RSys.State.fresh (K.k i) len mem (L.view i).shadow.pool L.cache
      (L.view i).hist ((L.view i).reseen (K.k i))) }

/-- Leaf entry `e` serves no user address, under any ASID: an entry of the upper half. -/
def NoUserLeaf (e : Hw.LeafEntry) : Prop :=
  ∀ asid va, Hw.inRange va = true → e.usable asid va = false

/-- No walk for a user address starts below walk entry `w`, under any ASID. -/
def NoUserWalk (w : Hw.WalkEntry) : Prop :=
  ∀ asid va, Hw.inRange va = true → w.covers asid va = false

/-- What can happen to the lane. -/
inductive Step (K : Cpus) : State K.n → State K.n → Prop
  /-- A step of CPU `i`'s own, in either mode, which keeps the memory's length. -/
  | cpu (i : Fin K.n) {L : State K.n} {st : RSys.State} :
      RSys.Own (K.k i) (L.view i) st → st.len = L.len → Step K L (L.set i st)
  /-- Walks through TTBR1, at EL1, add entries no user address matches, and any entry may leave. -/
  | others {L : State K.n} {c : Hw.Cache} :
      (∀ e ∈ c.leaves, e ∈ L.cache.leaves ∨ NoUserLeaf e) →
      (∀ w ∈ c.walks, w ∈ L.cache.walks ∨ NoUserWalk w) →
      Step K L { L with cache := c }
  /-- A remap, with every vCPU of every CPU stopped. -/
  | remap {L : State K.n} (len : Word) (mem : Word → Word) :
      (∀ i, (L.cpu i).exitRun = false ∧ (L.cpu i).ring = .parked) → Step K L (L.remap K len mem)

/-- The lane states reached from a lane just opened. -/
inductive Reach (K : Cpus) : State K.n → Prop
  | init (len : Word) (mem : Word → Word) (c : Hw.Cache) (old : Fin K.n → Array (Array Word)) :
      (∀ i, (old i).size = (K.k i).pages) → (∀ i, ∀ q ∈ old i, q.size = Shadow.ENTRIES) →
      Reach K (fresh K len mem c old)
  | step {L L' : State K.n} : Reach K L → Step K L L' → Reach K L'

theorem set_cpu_self {n : Nat} (L : State n) (i : Fin n) (st : RSys.State) :
    (L.set i st).cpu i = Local.of st := by
  simp [State.set]

theorem set_cpu_other {n : Nat} (L : State n) {i j : Fin n} (hj : j ≠ i) (st : RSys.State) :
    (L.set i st).cpu j = L.cpu j := by
  simp [State.set, hj]

theorem view_set_self {n : Nat} (L : State n) (i : Fin n) {st : RSys.State} (h : st.len = L.len) :
    (L.set i st).view i = st := by
  unfold State.view
  rw [set_cpu_self]
  cases st
  subst h
  rfl

theorem view_set_other {n : Nat} (L : State n) {i j : Fin n} (hj : j ≠ i) (st : RSys.State) :
    (L.set i st).view j = { L.view j with mem := st.mem, cache := st.cache } := by
  unfold State.view
  rw [set_cpu_other L hj]
  rfl

/-- No two CPUs of the lane share an ASID (`l2_asids`). -/
theorem asid_ne (K : Cpus) {i j : Fin K.n} (hj : j ≠ i) : (K.k j).asid ≠ (K.k i).asid := by
  intro h
  have hn : K.n ≤ Fence.MAX_VCPUS := by
    have := (K.k i).cpus_le
    rwa [K.cpus_eq] at this
  have h2 := congrArg BitVec.toNat h
  simp only [Cpu.asid, K.cpu_eq, BitVec.toNat_ofNat, Fence.asid] at h2
  have hn' : K.n ≤ 64 := hn
  have := j.isLt
  have := i.isLt
  apply hj
  apply Fin.ext
  have hij := (l2_asids K.n hn j.val j.isLt i.val i.isLt .exit .exit).2.2.2.mp
  have hj' := (l2_asids K.n hn j.val j.isLt j.val j.isLt .exit .exit).1
  have hi' := (l2_asids K.n hn i.val i.isLt i.val i.isLt .exit .exit).1
  apply hij
  apply BitVec.eq_of_toNat_eq
  rw [hj', hi']
  simp only [Fence.asid]
  omega

/-- What every reachable state of the lane keeps: each CPU's view is a state the two-vCPU model
reaches; and each CPU's walks are harmless while it owes a flush of the VM (`RSys.Based`), given the
walk entries it holds, unless no CPU has flushed the VM since the lane was opened. Then the TLBs and
walk caches may hold anything, a walk may cache anything, every CPU still owes its first flush, and
the first one empties them: so each CPU's walks are harmless for an empty cache too. -/
structure Ok (K : Cpus) (L : State K.n) : Prop where
  reach : ∀ i, RSys.Reach (K.k i) (L.view i)
  empty : ∀ i, RSys.Based (K.k i) (L.view i) Hw.Cache.empty
  walks : (∀ i, RSys.OwesVm (L.view i)) ∨ ∀ i, RSys.Based (K.k i) (L.view i) L.cache

/-- Walk entries another CPU added change nothing for this one. -/
theorem based_other {k : Cpu} {st : RSys.State} {c c' c₂ : Hw.Cache} (mem : Word → Word)
    (hc : ∀ w ∈ c'.walks, Sys.SeenWalk k w → w ∈ c.walks) (h : RSys.Based k st c) :
    RSys.Based k { st with mem, cache := c₂ } c' := by
  intro hv
  obtain ⟨len0, s0, hb⟩ := h hv
  exact ⟨len0, s0, hb.inv, hb.ipa, hb.words, RSys.seenOk_cache hc hb.seen⟩

/-- A CPU made anew over any old words has its own new shadow as its base. -/
theorem based_fresh (k : Cpu) (len : Word) (mem : Word → Word) (old : Array (Array Word))
    (c : Hw.Cache) (hsize : old.size = k.pages) (hrows : ∀ q ∈ old, q.size = Shadow.ENTRIES) :
    RSys.Based k (RSys.State.fresh k len mem old c [] [some ((RSys.oldPool k old).zero 0)])
      Hw.Cache.empty := by
  have hg := RSys.good_fresh k len mem old c [] [some ((RSys.oldPool k old).zero 0)] hsize hrows
  exact fun _ => ⟨len, _, hg.inv, hg.ipa, Shadow.Zeroed.refl _,
    RSys.seenOk_single hg.inv hg.ipa fun w hw => by simp [Hw.Cache.empty] at hw⟩

/-- No walk of a CPU starts below a walk entry of another CPU's ASID. -/
theorem not_seen_asid (K : Cpus) {i j : Fin K.n} (hj : j ≠ i) (w : Hw.WalkEntry)
    (ha : w.asid = (K.k i).asid) : ¬ Sys.SeenWalk (K.k j) w := fun ⟨va, _, hc⟩ => by
  simp only [Hw.WalkEntry.covers, Bool.and_eq_true, beq_iff_eq] at hc
  exact asid_ne K hj (hc.1.symm.trans ha)

theorem not_seen_upper {K : Cpus} (j : Fin K.n) {w : Hw.WalkEntry} (h : NoUserWalk w) :
    ¬ Sys.SeenWalk (K.k j) w := fun ⟨va, hva, hc⟩ => by
  rw [h _ va hva] at hc
  cases hc

/-- When each CPU's walks are harmless, given the walk entries it holds, they stay so. -/
theorem based_lane {K : Cpus} {L L' : State K.n} (hr : ∀ i, RSys.Reach (K.k i) (L.view i))
    (hs : Step K L L') (hb : ∀ i, RSys.Based (K.k i) (L.view i) L.cache) :
    ∀ i, RSys.Based (K.k i) (L'.view i) L'.cache := by
  have hrg := fun i => RSys.reach_rgood (hr i)
  intro j
  cases hs with
  | cpu i hown hlen =>
    rename_i st
    by_cases hj : j = i
    · rw [hj, view_set_self L i hlen]
      exact RSys.based_step (hrg i) hown (hb i)
    · rw [view_set_other L hj st]
      exact based_other st.mem (fun w hw hs => (RSys.own_walks hown w hw).resolve_right
        fun ha => not_seen_asid K hj w ha hs) (hb j)
  | others _ hw =>
    exact based_other L.mem (fun w hw' hs => (hw w hw').resolve_right
      fun hn => not_seen_upper j hn hs) (hb j)
  | remap len mem hstop =>
    exact RSys.based_step (hrg j) (.reset len mem (hstop j).1 (hstop j).2) (hb j)

/-- Every step of the lane keeps `Ok`. -/
theorem ok_step {K : Cpus} {L L' : State K.n} (h : Ok K L) (hs : Step K L L') : Ok K L' := by
  have hrg := fun i => RSys.reach_rgood (h.reach i)
  cases hs with
  | cpu i hown hlen =>
    rename_i st
    have hself := view_set_self L i hlen
    -- What the step adds, unless every CPU still owes the lane's first flush.
    have hnew : (∀ j, RSys.OwesVm (L.view j)) ∨
        ∀ e ∈ st.cache.leaves, e ∈ L.cache.leaves ∨
          (e.asid = (K.k i).asid ∧ Hw.global e.desc = false) :=
      h.walks.imp id fun hb => (RSys.own_new (hrg i) (hb i) hown).1
    refine ⟨fun j => ?_, fun j => ?_, ?_⟩
    · by_cases hj : j = i
      · rw [hj, hself]
        exact .step (h.reach i) (.own hown)
      · rw [view_set_other L hj st]
        refine .step (.step (h.reach j) (.own (.kernelWrite st.mem))) (.others ?_ ?_)
        · intro e he
          rcases hnew with ho | hn
          · exact Or.inr (Or.inr (ho j))
          rcases hn e he with h' | ⟨ha, hg⟩
          · exact Or.inl h'
          · refine Or.inr (Or.inl fun ⟨va, _, hu⟩ => ?_)
            simp only [Hw.LeafEntry.usable, hg, Bool.or_false, Bool.and_eq_true, beq_iff_eq] at hu
            exact asid_ne K hj (hu.2.symm.trans ha)
        · exact fun w hw' => (RSys.own_walks hown w hw').imp id (not_seen_asid K hj w)
    · by_cases hj : j = i
      · rw [hj, hself]
        exact RSys.based_step_empty (hrg i) hown (h.empty i)
      · rw [view_set_other L hj st]
        exact based_other st.mem (fun _ hw' _ => hw') (h.empty j)
    · refine h.walks.elim (fun ho => ?_) fun hb => Or.inr (based_lane h.reach (.cpu i hown hlen) hb)
      by_cases hv : RSys.OwesVm st
      · -- Every CPU still owes its first flush.
        left
        intro j
        by_cases hj : j = i
        · rw [hj, hself]; exact hv
        · rw [view_set_other L hj st]; exact ho j
      · -- The first flush of the VM: the cache holds only what this CPU filled after it.
        right
        intro j
        by_cases hj : j = i
        · rw [hj, hself]
          exact fun h' => absurd h' hv
        · rw [view_set_other L hj st]
          refine based_other st.mem
            (fun w hw' hsw => absurd hsw (not_seen_asid K hj w ?_)) (h.empty j)
          have hlive : st.exitRun = true ∨ st.ring ≠ .parked := by
            refine Classical.byContradiction fun hn => hv ?_
            refine RSys.owing_step (hrg i).good (ho i) (.own hown) ?_ ?_
            · cases he : st.exitRun
              · rfl
              · exact absurd (Or.inl he) hn
            · exact Classical.byContradiction fun hr => hn (Or.inr hr)
          obtain ⟨-, -, -, pool, -, hf⟩ :=
            ((ring_quiet_owing_vm (h.reach i) (ho i)).2.2 st (.own hown)).2 hlive
          rcases Sys.fill_walks_own hf w hw' with h' | h'
          · simp [Hw.Cache.empty] at h'
          · exact h'
  | others hl hw =>
    rename_i c
    refine ⟨fun j => .step (h.reach j) (.others (fun e he => ?_)
        fun w hw' => (hw w hw').imp id (not_seen_upper j)),
      fun j => based_other L.mem (fun _ hw' _ => hw') (h.empty j),
      h.walks.imp id (based_lane h.reach (.others hl hw))⟩
    rcases hl e he with h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl fun ⟨va, hva, hu⟩ => by rw [h' _ va hva] at hu; cases hu)
  | remap len mem hstop =>
    have hown : ∀ i, RSys.Own (K.k i) (L.view i) ((L.remap K len mem).view i) :=
      fun i => .reset len mem (hstop i).1 (hstop i).2
    exact ⟨fun i => .step (h.reach i) (.own (hown i)),
      fun i => RSys.based_step_empty (hrg i) (hown i) (h.empty i),
      h.walks.imp (fun _ _ => Or.inl rfl) (based_lane h.reach (.remap len mem hstop))⟩

theorem reach_ok {K : Cpus} {L : State K.n} (h : Reach K L) : Ok K L := by
  induction h with
  | init len mem c old hsize hrows =>
    exact ⟨fun j => .init len mem (old j) c (hsize j) (hrows j),
      fun j => based_fresh (K.k j) len mem (old j) c (hsize j) (hrows j),
      Or.inl fun _ => Or.inl rfl⟩
  | step _ hs ih => exact ok_step ih hs

/-- Each CPU's view of a reachable lane state is a state the two-vCPU model reaches: another CPU's
step, in either mode, writes the memory and adds only entries of that CPU's ASID and no global
leaf, which this CPU can never use, or, before the lane's first flush of the VM, entries that flush
removes. -/
theorem reach_view {K : Cpus} {L : State K.n} (h : Reach K L) :
    ∀ j, RSys.Reach (K.k j) (L.view j) :=
  (reach_ok h).reach

/-- The states of the lane after a CPU of it has flushed the VM: from the first state in which some
CPU owes no such flush (every CPU of a lane just opened owes one). -/
inductive Flushed (K : Cpus) : State K.n → Prop
  | first {L : State K.n} (i : Fin K.n) : Reach K L → ¬ RSys.OwesVm (L.view i) → Flushed K L
  | step {L L' : State K.n} : Flushed K L → Step K L L' → Flushed K L'

theorem Flushed.reach {K : Cpus} {L : State K.n} (h : Flushed K L) : Reach K L := by
  induction h with
  | first _ hr _ => exact hr
  | step _ hs ih => exact .step ih hs

/-- From the lane's first flush of the VM on, each CPU's walks are harmless while it owes one, given
the walk entries it holds. -/
theorem Flushed.based {K : Cpus} {L : State K.n} (h : Flushed K L) :
    ∀ i, RSys.Based (K.k i) (L.view i) L.cache := by
  induction h with
  | first i hr hn => exact (reach_ok hr).walks.resolve_left fun ho => hn (ho i)
  | step hf hs ih => exact based_lane (reach_ok hf.reach).reach hs ih

end Wall.Smp
