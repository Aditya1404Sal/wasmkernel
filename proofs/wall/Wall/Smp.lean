-- SPDX-License-Identifier: MIT
-- Copyright (C) 2026 unkernel contributors

import Wall.RingGood

/-!
The lane's CPUs together, in exit mode and in ring mode: they share the kernel's memory and one
cache of TLB and walk-cache entries (`Wall/Hw.lean` takes one cache for every PE and vCPU of the
VM), and each has its own shadow, pending operation, two vCPUs, ring word, published orders, the
pool images its walks may read, and history.

A step is one CPU's own step (`RSys.Own`) on its view of the lane, or the EL1 half's walks through
TTBR1, which add only entries no user address matches, and the leaving of any entry. Each CPU's
view of every reachable lane state is a state the two-vCPU model reaches (`reach_view`): the other
CPUs' steps are, for it, writes to the memory and the `others` step of `RSys.Step`, since a CPU adds
only entries of its own ASID and no global leaf, on either vCPU (`RSys.own_new`), and no two CPUs
share an ASID (`l2_asids`; a CPU's two vCPUs share its ASID). So every layer-3 theorem about one CPU
holds for each CPU of the lane.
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

/-- The lane made anew (`Lane::open`, and `Lane::remap`, which needs every CPU gone): every CPU
just made over its pool's old words, in exit mode with its ring vCPU parked, the cache as it was. -/
def fresh (K : Cpus) (len : Word) (mem : Word → Word) (c : Hw.Cache)
    (old : Fin K.n → Array (Array Word)) : State K.n :=
  { len, mem, cache := c,
    cpu := fun i => Local.of (RSys.State.fresh (K.k i) len mem (old i) c []) }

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

/-- The lane states reached from a lane made anew. -/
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

/-- Each CPU's view of a reachable lane state is a state the two-vCPU model reaches: another CPU's
step, in either mode, writes the memory and adds only entries of that CPU's ASID and no global
leaf, which this CPU can never use. -/
theorem reach_view {K : Cpus} {L : State K.n} (h : Reach K L) :
    ∀ j, RSys.Reach (K.k j) (L.view j) := by
  induction h with
  | init len mem c old hsize hrows =>
    intro j
    exact RSys.Reach.init len mem (old j) c (hsize j) (hrows j)
  | @step L L' _ hs ih =>
    intro j
    cases hs with
    | cpu i hown hlen =>
      rename_i st
      by_cases hj : j = i
      · rw [hj, view_set_self L i hlen]
        exact .step (ih i) (.own hown)
      · rw [view_set_other L hj st]
        obtain ⟨hl, hw⟩ := RSys.own_new (RSys.reach_rgood (ih i)) hown
        have hne := asid_ne K hj
        refine .step (.step (ih j) (.own (.kernelWrite st.mem))) (.others ?_ ?_)
        · intro e he
          rcases hl e he with h | ⟨ha, hg⟩
          · exact Or.inl h
          · refine Or.inr fun ⟨va, _, hu⟩ => ?_
            simp only [Hw.LeafEntry.usable, hg, Bool.or_false, Bool.and_eq_true, beq_iff_eq] at hu
            exact hne (hu.2.symm.trans ha)
        · intro w hw'
          rcases hw w hw' with h | ha
          · exact Or.inl h
          · refine Or.inr fun ⟨va, _, hc⟩ => ?_
            simp only [Hw.WalkEntry.covers, Bool.and_eq_true, beq_iff_eq] at hc
            exact hne (hc.1.symm.trans ha)
    | others hl hw =>
      refine .step (ih j) (.others (fun e he => ?_) (fun w hw' => ?_))
      · rcases hl e he with h | h
        · exact Or.inl h
        · exact Or.inr fun ⟨va, hva, hu⟩ => by rw [h _ va hva] at hu; cases hu
      · rcases hw w hw' with h | h
        · exact Or.inl h
        · exact Or.inr fun ⟨va, hva, hc⟩ => by rw [h _ va hva] at hc; cases hc

end Wall.Smp
