-- SPDX-License-Identifier: MIT
-- Copyright (C) 2026 unkernel contributors

import Wall.ShadowFacts
import Wall.Layer2
import Std.Tactic.BVDecide

/-!
One CPU of the lane in exit mode, as a system: the kernel's memory, the CPU's shadow and the TLB
operation it owes, what the CPU's TLBs and walk caches hold, whether its vCPU runs, and a history
of what happened on this CPU.

The host changes the shadow only while the vCPU is stopped (`fill`, `flush`, `setPgd`, the code-page
range clears of `prepare_entry`, a CPU reset). The kernel writes its memory at any time. `enter` is
the stub at a resume: the hardware may fill between any two of its TLB orders, then EL0 runs. While
EL0 runs the hardware may fill at any time and EL0 accesses memory. Other CPUs, and the EL1 half
TTBR1 maps, only add entries EL0 of this CPU can never use, and any entry may leave the cache at any
time (`others`).

`Good` is what every reachable state keeps: the shadow invariant, and for every entry EL0 could use,
either it agrees with the shadow or the owed operation removes it; every leaf of the shadow was
filled from the kernel's tables with no flush or switch since; every access was legal.

What fills and clears do to the shadow's leaves is proven in `Wall/ShadowFacts.lean`; this file
defines the system and proves `Good` of every reachable state.
-/

namespace Wall

/-! The TLB operation a CPU owes, read as what it removes. -/

/-- `op` removes leaf entry `e` when the stub runs it for the entry's ASID, if `e` is not global:
a flush of the VM or of the ASID, or a page list that holds `e`'s page. -/
def TlbOp.Hits : TlbOp → Hw.LeafEntry → Prop
  | .none, _ => False
  | .pages ps, e => ∃ v ∈ ps, Hw.page v = e.vpn
  | .asid, _ => True
  | .vm, _ => True

/-- `op` removes every walk entry of the ASID: a flush of the VM or of the ASID. -/
def TlbOp.Wide : TlbOp → Prop
  | .asid => True
  | .vm => True
  | _ => False

theorem merge_none_right (x : TlbOp) : Tlb.merge x .none = x := by cases x <;> rfl

theorem hits_merge {x y : TlbOp} {e : Hw.LeafEntry} (h : x.Hits e ∨ y.Hits e) :
    (Tlb.merge x y).Hits e := by
  cases x with
  | none => simpa [Tlb.merge, TlbOp.Hits] using h
  | vm => cases y <;> trivial
  | asid => cases y <;> trivial
  | pages p =>
    cases y with
    | none => simpa [Tlb.merge, TlbOp.Hits] using h
    | vm => trivial
    | asid => trivial
    | pages q =>
      rw [Tlb.merge_pages]
      split
      · trivial
      · obtain ⟨v, hv, he⟩ | ⟨v, hv, he⟩ := h
        · exact ⟨v, List.mem_append_left _ hv, he⟩
        · exact ⟨v, List.mem_append_right _ hv, he⟩

theorem wide_merge {x y : TlbOp} (h : x.Wide ∨ y.Wide) : (Tlb.merge x y).Wide := by
  cases x <;> cases y <;> simp_all [Tlb.merge, TlbOp.Wide]

theorem vm_merge {x y : TlbOp} (h : x = .vm ∨ y = .vm) : Tlb.merge x y = .vm := by
  cases x <;> cases y <;> simp_all [Tlb.merge]

/-- What a range clear's operation covers, it removes for every address in the page. -/
theorem covers_hits {op : TlbOp} {va : Word} {e : Hw.LeafEntry} (hc : op.Covers (untag va))
    (hp : Hw.page va = e.vpn) : op.Hits e := by
  cases op with
  | none => exact hc.elim
  | pages ps =>
    refine ⟨_, hc, ?_⟩
    rw [← hp]
    simp only [Hw.page, untag, Lane.PAGE]
    bv_decide
  | asid => trivial
  | vm => trivial

namespace Sys

open Shadow (ROOT ENTRIES PoolView)

/-- One CPU of a lane: CPU `cpu` of `cpus`, with a shadow pool of `pages` table pages. -/
structure Cpu where
  cpus : Nat
  cpu : Nat
  pages : Nat
  cpu_lt : cpu < cpus
  cpus_le : cpus ≤ Fence.MAX_VCPUS
  pages_gt : ROOT < pages
  pages_le : pages * 4096 ≤ Fence.POOL_LEN

/-- Its TTBR0_EL1 value (`ttbr0` in vcpu.rs). -/
def Cpu.root (k : Cpu) : Word := Fence.ttbr0 k.cpus k.cpu

/-- Its ASID, the one in TTBR0's bits 63:48 (`l2_ttbr_roots`). -/
def Cpu.asid (k : Cpu) : Word := BitVec.ofNat 64 (Fence.asid k.cpu)

/-- The IPA of its pool (`HostLayout::pool`). -/
def Cpu.poolIpa (k : Cpu) : Word := BitVec.ofNat 64 (Fence.poolSlot k.cpus k.cpu).ipa

theorem Cpu.ipa_lt (k : Cpu) : (Fence.poolSlot k.cpus k.cpu).ipa + Fence.POOL_LEN ≤ 2 ^ 48 := by
  have h1 := k.cpu_lt
  have h2 := k.cpus_le
  simp only [Fence.poolSlot, Fence.HOST_IPA, Fence.UNIT, Fence.POOL_LEN, Fence.MAX_VCPUS] at *
  omega

theorem Cpu.poolIpa_toNat (k : Cpu) : k.poolIpa.toNat = (Fence.poolSlot k.cpus k.cpu).ipa := by
  unfold Cpu.poolIpa
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by have := k.ipa_lt; omega)

/-- The walk's root is the pool's first page: layer 2's `l2_ttbr_roots`, so no assumption about
TTBR0 is left. -/
theorem Cpu.root_addr (k : Cpu) : k.root &&& Hw.ADDR = k.poolIpa := by
  apply BitVec.eq_of_toNat_eq
  rw [k.poolIpa_toNat]
  exact (l2_ttbr_roots k.cpus k.cpu k.cpus_le k.cpu_lt).1

theorem Cpu.ipa_aligned (k : Cpu) : k.poolIpa &&& 0xfff = 0 := by
  apply BitVec.eq_of_toNat_eq
  have h : (0xfff : Word).toNat = 2 ^ 12 - 1 := rfl
  rw [BitVec.toNat_and, h, Nat.and_two_pow_sub_one_eq_mod, k.poolIpa_toNat]
  show _ = 0
  simp only [Fence.poolSlot, Fence.HOST_IPA, Fence.UNIT, Fence.POOL_LEN]
  omega

theorem Cpu.ipa_end (k : Cpu) : k.poolIpa.toNat + k.pages * 4096 ≤ 2 ^ 48 := by
  rw [k.poolIpa_toNat]
  have := k.ipa_lt
  have := k.pages_le
  omega

/-- What happened on the CPU, newest first. -/
inductive Event
  /-- `kw_flush_tlb_range(b, e)`; `e = 0` is a flush of everything (`flush` in vcpu.rs). -/
  | flush (b e : Word)
  /-- `kw_set_pgd(pgd)`: a new address space. -/
  | switch (pgd : Word)
  /-- A CPU reset: `Runner::new`, after a remap too. -/
  | reset
  /-- A fill of the memory of `len` bytes from the tables at `pgd`: the kernel's memory at the
  moments of the fill, and `rd`, the word the fill read at each address. -/
  | fill (len : Word) (moments : List (Word → Word)) (rd : Word → Word) (pgd : Word)
  /-- EL0 accessed untagged address `va` for `a` and reached physical address `pa`. -/
  | access (va : Word) (a : Access) (pa : Word)

/-- Event `ev` takes away what was filled for `va`: a flush of the page or of everything, a
switch, a reset. -/
def Event.Takes : Event → Word → Prop
  | .flush b e, va => e = 0 ∨ (b < e ∧ b >>> 12 ≤ va >>> 12 ∧ va >>> 12 ≤ (e - 1) >>> 12)
  | .switch _, _ => True
  | .reset, _ => True
  | .fill .., _ => False
  | .access .., _ => False

/-- Each word `rd` gives is the memory's at one of the moments: each table read of a fill is one
64-bit read at some moment during the fill. -/
def ReadDuring (moments : List (Word → Word)) (rd : Word → Word) : Prop :=
  ∀ x, ∃ m ∈ moments, rd x = m x

/-- Shadow leaf `d` for `va` comes from a fill in `hist`: kwemu's walk of what that fill read
ended on a PTE whose `leaf_attr` is `d`, with nothing since that takes `va` away. -/
def Prov (hist : List Event) (va d : Word) : Prop :=
  ∃ newer len ms rd pgd older e, hist = newer ++ Event.fill len ms rd pgd :: older ∧
    ReadDuring ms rd ∧ Kwemu.walk (memOf len rd) pgd va = .leaf e ∧
    Lane.leafAttr (Lane.kernelLeaf len e) = some d ∧ ∀ ev ∈ newer, ¬ ev.Takes va

/-- An access to `va` for `a` that reached `pa`, after history `older`, was legal: kwemu's walk
of the kernel's tables, as a fill read them, allowed it to the same page, and nothing since took
`va` away. -/
def Legal (older : List Event) (va : Word) (a : Access) (pa : Word) : Prop :=
  ∃ mid len ms rd pgd oldest e, older = mid ++ Event.fill len ms rd pgd :: oldest ∧
    ReadDuring ms rd ∧ Kwemu.walk (memOf len rd) pgd va = .leaf e ∧
    Kwemu.allows e a = true ∧ Kwemu.pa e = pa ∧ ∀ ev ∈ mid, ¬ ev.Takes va

/-- The CPU and what surrounds it. -/
structure State where
  /-- The memory's length and the kernel's memory. -/
  len : Word
  mem : Word → Word
  /-- The address space `set_pgd` last gave the CPU. -/
  pgd : Option Word
  shadow : Shadow.State
  /-- `Runner::pending`: the TLB operation owed besides the shadow's flags. -/
  pending : TlbOp
  /-- What the TLBs and walk caches hold. -/
  cache : Hw.Cache
  /-- The vCPU runs (EL0 or the stub), or is stopped at an exit. -/
  running : Bool
  hist : List Event

/-- The operation the next entry runs: `prepare_entry`'s `merge(pending, take_pending())`. -/
def owedOf (P : TlbOp) (s : Shadow.State) : TlbOp := Tlb.merge P (Shadow.takePending s).2

def State.owed (st : State) : TlbOp := owedOf st.pending st.shadow

/-- What a fill adds to the pending operation (`fill` in vcpu.rs). -/
def upgradeOp : Shadow.Fill → TlbOp
  | .upgraded v => .pages [v]
  | _ => .none

/-- EL0 of the CPU could use leaf entry `e` for some user address. -/
def SeenLeaf (k : Cpu) (e : Hw.LeafEntry) : Prop :=
  ∃ va, Hw.inRange va = true ∧ e.usable k.asid va = true

/-- A walk of the CPU for some user address could start below walk entry `w`. -/
def SeenWalk (k : Cpu) (w : Hw.WalkEntry) : Prop :=
  ∃ va, Hw.inRange va = true ∧ w.covers k.asid va = true

/-- Whether TTBR0 walks are on after TLB order `op`, `on` before it: the stub turns them on after a
flush of the VM (TLBI VMALLE1IS, DSB ISH, then TCR_EL1.EPD0 = 0 and ISB) and leaves them as they
were after any other order. -/
def walksAfter (on : Bool) : Tlbi → Bool
  | .vmalle1is => true
  | _ => on

/-- The stub at a resume, entered with TTBR0 walks on or off (`on`): it runs its TLB orders in
turn while the CPU may fill before each order and after the last, from a pool that does not change
meanwhile, but only while walks are on (`Hw.FillIf`).

Arm ARM (DDI 0487), "Translation Lookaside Buffers (TLBs)": while the VM's EL1&0 regime is in
context the CPU may walk and cache at any time, the stub's own run at EL1 included. -/
inductive StubRun (k : Cpu) (s : Shadow.State) : Bool → List Tlbi → Hw.Cache → Hw.Cache → Prop
  | nil {on : Bool} {c c' : Hw.Cache} (pool : Word → Option Word) : PoolView s pool →
      Hw.FillIf on c pool k.root k.asid c' → StubRun k s on [] c c'
  | cons {on : Bool} {op : Tlbi} {ops : List Tlbi} {c c₁ c' : Hw.Cache}
      (pool : Word → Option Word) :
      PoolView s pool → Hw.FillIf on c pool k.root k.asid c₁ →
      StubRun k s (walksAfter on op) ops (Hw.apply op c₁) c' → StubRun k s on (op :: ops) c c'

/-- A CPU just made (`Runner::new`), over memory `mem` of `len` bytes: a new shadow over the pool's
old words (`Shadow::new` zeroes the root only), a pending flush of the VM, the cache as it was. -/
def State.fresh (k : Cpu) (len : Word) (mem : Word → Word) (old : Array (Array Word))
    (c : Hw.Cache) (hist : List Event) : State :=
  { len, mem, pgd := none,
    shadow := ({ Shadow.new k.pages k.poolIpa with pool := old } : Shadow.State).zero 0,
    pending := .vm, cache := c, running := false, hist := .reset :: hist }

/-- What the CPU itself, its host thread and the kernel do. -/
inductive Own (k : Cpu) : State → State → Prop
  /-- A fill (`Runner::fill`), with the vCPU stopped, reading the memory at moments during it. -/
  | fill {st : State} {pgd va : Word} {a : Access} {ms : List (Word → Word)} {rd : Word → Word}
      {s' : Shadow.State} {r : Shadow.Fill} :
      st.running = false → st.pgd = some pgd → ReadDuring (st.mem :: ms) rd →
      Shadow.fill (memOf st.len rd) st.len pgd va a st.shadow = (s', r) →
      Own k st { st with
        mem := (st.mem :: ms).getLast (by simp)
        shadow := s'
        pending := Tlb.merge st.pending (upgradeOp r)
        hist := .fill st.len (st.mem :: ms) rd pgd :: st.hist }
  /-- `kw_flush_tlb_range` (`Runner::flush`). -/
  | flush {st : State} {b e : Word} {s' : Shadow.State} {op : TlbOp} :
      st.running = false →
      (if e = 0 then Shadow.clearAll st.shadow else Shadow.clearRange b e st.shadow) = (s', op) →
      Own k st { st with
        shadow := s'
        pending := Tlb.merge st.pending op
        hist := .flush b e :: st.hist }
  /-- `kw_set_pgd` (`Runner::switch`). -/
  | setPgd {st : State} {pgd : Word} {s' : Shadow.State} {op : TlbOp} :
      st.running = false → Shadow.clearAll st.shadow = (s', op) →
      Own k st { st with
        shadow := s'
        pending := Tlb.merge st.pending op
        pgd := some pgd
        hist := .switch pgd :: st.hist }
  /-- `prepare_entry`'s range clear of a code page past what the stub cleans per entry. -/
  | trimCode {st : State} {b e : Word} {s' : Shadow.State} {op : TlbOp} :
      st.running = false → Shadow.clearRange b e st.shadow = (s', op) →
      Own k st { st with shadow := s', pending := Tlb.merge st.pending op }
  /-- A CPU reset: the CPU is made again (after a remap too, which needs every CPU gone). -/
  | reset {st : State} (len : Word) (mem : Word → Word) :
      st.running = false → Own k st (State.fresh k len mem st.shadow.pool st.cache st.hist)
  /-- The kernel, on any CPU, or EL0 writes the memory. -/
  | kernelWrite {st : State} (mem : Word → Word) : Own k st { st with mem }
  /-- `prepare_entry` and the stub: the data page gets `tlb_words` of the owed operation, the
  stub runs it, and EL0 runs. An entry that owes a flush of the VM starts with TTBR0 walks off
  (`Runner::enter` sets TCR_EL1.EPD0), and the stub turns them on after that flush. That the CPU
  then continues no walk from a walk entry it cached before is assumption 3h in docs/wall.md. -/
  | enter {st : State} {c : Hw.Cache} :
      st.running = false →
      StubRun k st.shadow (!(Tlb.words st.owed).vmFlush) (Stub.entry (Tlb.words st.owed) k.asid)
        st.cache c →
      Own k st { st with
        shadow := (Shadow.takePending st.shadow).1
        pending := .none
        cache := c
        running := true }
  /-- The CPU fills its TLBs and walk caches while the vCPU runs. -/
  | hwFill {st : State} (pool : Word → Option Word) {c : Hw.Cache} :
      st.running = true → PoolView st.shadow pool → Hw.Fill st.cache pool k.root k.asid c →
      Own k st { st with cache := c }
  /-- An exit: the vCPU stops. -/
  | exit {st : State} : st.running = true → Own k st { st with running := false }
  /-- EL0 accesses `va` for `a` through what `Hw.Fetch` gives it. -/
  | access {st : State} (pool : Word → Option Word) {va d : Word} {a : Access} :
      st.running = true → PoolView st.shadow pool → Hw.Fetch st.cache pool k.root k.asid va d →
      (Arm.el0Page d).allows a = true →
      Own k st { st with hist := .access (untag va) a (d &&& Hw.ADDR) :: st.hist }

/-- What can happen to the CPU: its own steps, and the rest of the lane's. Other CPUs, and walks
through TTBR1, add only entries this CPU's EL0 can never use, and any entry may leave. In this
one-CPU model that is a premise; `Wall/Smp.lean` proves it of the lane's other CPUs, which fill
only entries of their own ASID and no global leaf (`own_new`). -/
inductive Step (k : Cpu) : State → State → Prop
  | own {st st' : State} : Own k st st' → Step k st st'
  | others {st : State} {c : Hw.Cache} :
      (∀ e ∈ c.leaves, e ∈ st.cache.leaves ∨ ¬ SeenLeaf k e) →
      (∀ w ∈ c.walks, w ∈ st.cache.walks ∨ ¬ SeenWalk k w) →
      Step k st { st with cache := c }

/-- The states a CPU reaches from being made. -/
inductive Reach (k : Cpu) : State → Prop
  | init (len : Word) (mem : Word → Word) (old : Array (Array Word)) (c : Hw.Cache) :
      old.size = k.pages → (∀ q ∈ old, q.size = ENTRIES) →
      Reach k (State.fresh k len mem old c [])
  | step {st st' : State} : Reach k st → Step k st st' → Reach k st'

/-! What every reachable state keeps. -/

/-- Leaf entry `e` gives every user address of its page the shadow's leaf. -/
def LeafOk (s : Shadow.State) (e : Hw.LeafEntry) : Prop :=
  ∀ va, Hw.inRange va = true → Hw.page va = e.vpn →
    s.leafOf (untag va) = some (Hw.asPage e.level e.desc e.vpn)

/-- Walk entry `w` links a pool page with the level the walk expects there. -/
def Placed (s : Shadow.State) (w : Hw.WalkEntry) : Prop :=
  w.level + 1 ≤ ROOT ∧ ∃ p, s.HasLevel p (ROOT - (w.level + 1)) ∧
    w.table.toNat = s.poolIpa.toNat + p * 4096

/-- Walk entry `w` links, for every user address it serves, the table of the shadow's walk. -/
def WalkOk (s : Shadow.State) (w : Hw.WalkEntry) : Prop :=
  Placed s w ∧ ∀ va, Hw.inRange va = true → Hw.prefixAt va w.level = w.vaPrefix →
    ∃ p, s.tableAt (untag va) (w.level + 1) = some p ∧
      w.table.toNat = s.poolIpa.toNat + p * 4096

structure Good (k : Cpu) (st : State) : Prop where
  inv : Shadow.Inv st.len st.shadow
  ipa : st.shadow.poolIpa = k.poolIpa
  pages : st.shadow.pages = k.pages
  /-- EL0 runs with nothing owed. -/
  idle : st.running = true → st.owed = .none
  /-- Each leaf entry EL0 could use agrees with the shadow or the owed operation removes it, and
  is not global unless a flush of the VM is owed. -/
  leaves : ∀ e ∈ st.cache.leaves, SeenLeaf k e →
    (LeafOk st.shadow e ∨ st.owed.Hits e) ∧ (Hw.global e.desc = false ∨ st.owed = .vm)
  /-- Each walk entry a walk could start below agrees with the shadow or the owed operation
  removes it, and links a page with its level unless a flush of the VM is owed. -/
  walks : ∀ w ∈ st.cache.walks, SeenWalk k w →
    (WalkOk st.shadow w ∨ st.owed.Wide) ∧ (Placed st.shadow w ∨ st.owed = .vm)
  prov : ∀ va d, st.shadow.leafOf va = some d → Prov st.hist va d
  legal : ∀ newer va a pa older, st.hist = newer ++ Event.access va a pa :: older →
    Legal older va a pa

/-! The owed operation. -/

theorem owed_vm {P : TlbOp} {s : Shadow.State} (h : P = .vm ∨ s.relevelled = true) :
    owedOf P s = .vm := by
  unfold owedOf
  rcases h with rfl | h
  · exact vm_merge (Or.inl rfl)
  · exact vm_merge (Or.inr (by simp [Shadow.takePending, h]))

theorem vm_owed {P : TlbOp} {s : Shadow.State} (h : owedOf P s = .vm) :
    P = .vm ∨ s.relevelled = true := by
  unfold owedOf at h
  cases hr : s.relevelled
  · cases hd : s.dropped <;> cases P <;> simp_all [Shadow.takePending, Tlb.merge]
  · exact Or.inr rfl

theorem hits_owed {P : TlbOp} {s : Shadow.State} {e : Hw.LeafEntry} (h : (owedOf P s).Hits e) :
    P.Hits e ∨ s.dropped = true ∨ s.relevelled = true := by
  cases hr : s.relevelled
  · cases hd : s.dropped
    · left
      have he : owedOf P s = P := by
        unfold owedOf
        simp [Shadow.takePending, hr, hd, merge_none_right]
      rwa [he] at h
    · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem owed_hits {P : TlbOp} {s : Shadow.State} {e : Hw.LeafEntry}
    (h : P.Hits e ∨ s.dropped = true ∨ s.relevelled = true) : (owedOf P s).Hits e := by
  unfold owedOf
  apply hits_merge
  rcases h with h | h | h
  · exact Or.inl h
  · right
    cases hr : s.relevelled <;> simp [Shadow.takePending, hr, h, TlbOp.Hits]
  · right
    simp [Shadow.takePending, h, TlbOp.Hits]

theorem wide_owed {P : TlbOp} {s : Shadow.State} (h : (owedOf P s).Wide) :
    P.Wide ∨ s.dropped = true ∨ s.relevelled = true := by
  cases hr : s.relevelled
  · cases hd : s.dropped
    · left
      have he : owedOf P s = P := by
        unfold owedOf
        simp [Shadow.takePending, hr, hd, merge_none_right]
      rwa [he] at h
    · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem owed_wide {P : TlbOp} {s : Shadow.State}
    (h : P.Wide ∨ s.dropped = true ∨ s.relevelled = true) : (owedOf P s).Wide := by
  unfold owedOf
  apply wide_merge
  rcases h with h | h | h
  · exact Or.inl h
  · right
    cases hr : s.relevelled <;> simp [Shadow.takePending, hr, h, TlbOp.Wide]
  · right
    simp [Shadow.takePending, h, TlbOp.Wide]

/-! A host step: what it does to the cache's agreement. -/

/-- A change of the shadow that removes or changes leaves only where its operation covers them or
the flags owe a flush, and keeps tables and levels likewise, keeps every entry agreeing with the
shadow or removed by the operation owed after it. -/
theorem host_cache (k : Cpu) {s s' : Shadow.State} {P op : TlbOp} {c : Hw.Cache}
    (hipa : s'.poolIpa = s.poolIpa)
    (hleaf : ∀ va d, s.leafOf va = some d →
      s'.leafOf va = some d ∨ op.Covers va ∨ s'.dropped = true ∨ s'.relevelled = true)
    (htab : ∀ va n p, n ≤ ROOT → s.tableAt va n = some p →
      s'.tableAt va n = some p ∨ op.Wide ∨ s'.dropped = true ∨ s'.relevelled = true)
    (hlev : ∀ p l, s.HasLevel p l → s'.HasLevel p l ∨ s'.relevelled = true)
    (hdr : s.dropped = true → s'.dropped = true) (hrl : s.relevelled = true → s'.relevelled = true)
    (hl : ∀ e ∈ c.leaves, SeenLeaf k e →
      (LeafOk s e ∨ (owedOf P s).Hits e) ∧ (Hw.global e.desc = false ∨ owedOf P s = .vm))
    (hw : ∀ w ∈ c.walks, SeenWalk k w →
      (WalkOk s w ∨ (owedOf P s).Wide) ∧ (Placed s w ∨ owedOf P s = .vm)) :
    (∀ e ∈ c.leaves, SeenLeaf k e →
      (LeafOk s' e ∨ (owedOf (Tlb.merge P op) s').Hits e) ∧
        (Hw.global e.desc = false ∨ owedOf (Tlb.merge P op) s' = .vm)) ∧
    (∀ w ∈ c.walks, SeenWalk k w →
      (WalkOk s' w ∨ (owedOf (Tlb.merge P op) s').Wide) ∧
        (Placed s' w ∨ owedOf (Tlb.merge P op) s' = .vm)) := by
  have hvm : owedOf P s = .vm → owedOf (Tlb.merge P op) s' = .vm := fun h => by
    rcases vm_owed h with h | h
    · exact owed_vm (Or.inl (vm_merge (Or.inl h)))
    · exact owed_vm (Or.inr (hrl h))
  have hhits : ∀ e, (owedOf P s).Hits e → (owedOf (Tlb.merge P op) s').Hits e := fun e h => by
    rcases hits_owed h with h | h | h
    · exact owed_hits (Or.inl (hits_merge (Or.inl h)))
    · exact owed_hits (Or.inr (Or.inl (hdr h)))
    · exact owed_hits (Or.inr (Or.inr (hrl h)))
  have hwide : (owedOf P s).Wide → (owedOf (Tlb.merge P op) s').Wide := fun h => by
    rcases wide_owed h with h | h | h
    · exact owed_wide (Or.inl (wide_merge (Or.inl h)))
    · exact owed_wide (Or.inr (Or.inl (hdr h)))
    · exact owed_wide (Or.inr (Or.inr (hrl h)))
  refine ⟨fun e he hs => ⟨?_, ?_⟩, fun w hw' hs => ⟨?_, ?_⟩⟩
  · rcases (hl e he hs).1 with hok | hh
    · by_cases hok' : LeafOk s' e
      · exact Or.inl hok'
      · right
        have hex : ∃ va, Hw.inRange va = true ∧ Hw.page va = e.vpn ∧
            s'.leafOf (untag va) ≠ some (Hw.asPage e.level e.desc e.vpn) := by
          refine Classical.byContradiction fun hne => hok' fun va hr hp => ?_
          exact Classical.byContradiction fun h => hne ⟨va, hr, hp, h⟩
        obtain ⟨va, hr, hp, hne⟩ := hex
        rcases hleaf _ _ (hok va hr hp) with h | h | h | h
        · exact absurd h hne
        · exact owed_hits (Or.inl (hits_merge (Or.inr (covers_hits h hp))))
        · exact owed_hits (Or.inr (Or.inl h))
        · exact owed_hits (Or.inr (Or.inr h))
    · exact Or.inr (hhits e hh)
  · rcases (hl e he hs).2 with h | h
    · exact Or.inl h
    · exact Or.inr (hvm h)
  · rcases (hw w hw' hs).1 with hok | hh
    · by_cases hx : op.Wide ∨ s'.dropped = true ∨ s'.relevelled = true
      · right
        rcases hx with h | h | h
        · exact owed_wide (Or.inl (wide_merge (Or.inr h)))
        · exact owed_wide (Or.inr (Or.inl h))
        · exact owed_wide (Or.inr (Or.inr h))
      · left
        obtain ⟨⟨hl1, p, hp, ht⟩, hall⟩ := hok
        have hkeep : ∀ va n q, n ≤ ROOT → s.tableAt va n = some q → s'.tableAt va n = some q :=
          fun va n q hn h => by
            rcases htab va n q hn h with h' | h' | h' | h'
            · exact h'
            · exact absurd (Or.inl h') hx
            · exact absurd (Or.inr (Or.inl h')) hx
            · exact absurd (Or.inr (Or.inr h')) hx
        have hp' : s'.HasLevel p (ROOT - (w.level + 1)) := by
          rcases hlev p _ hp with h | h
          · exact h
          · exact absurd (Or.inr (Or.inr h)) hx
        refine ⟨⟨hl1, p, hp', by rw [hipa]; exact ht⟩, fun va hr hpre => ?_⟩
        obtain ⟨q, hq, hqt⟩ := hall va hr hpre
        exact ⟨q, hkeep _ _ q hl1 hq, by rw [hipa]; exact hqt⟩
    · exact Or.inr (hwide hh)
  · rcases (hw w hw' hs).2 with ⟨hl1, p, hp, ht⟩ | h
    · rcases hlev p _ hp with h | h
      · exact Or.inl ⟨hl1, p, h, by rw [hipa]; exact ht⟩
      · exact Or.inr (owed_vm (Or.inr h))
    · exact Or.inr (hvm h)

/-! The hardware's fills. -/

/-- Where a walk may start when the walk entries a walk could use agree with the shadow: the
table of the shadow's walk at that level. -/
theorem start_ok (k : Cpu) {s : Shadow.State} (hroot : k.root &&& Hw.ADDR = s.poolIpa)
    {c : Hw.Cache} (hw : ∀ w ∈ c.walks, SeenWalk k w → WalkOk s w) {va : Word}
    (hva : Hw.inRange va = true) {n : Nat} {t : Word} (hs : Hw.Start c k.root k.asid va n t) :
    n ≤ ROOT ∧ ∃ p, s.tableAt (untag va) n = some p ∧ t.toNat = s.poolIpa.toNat + p * 4096 := by
  cases hs with
  | root => exact ⟨Nat.zero_le _, 0, rfl, by rw [hroot]; simp⟩
  | cached w hw' hcov =>
    obtain ⟨⟨hl1, -⟩, hall⟩ := hw w hw' ⟨va, hva, hcov⟩
    have hpre : Hw.prefixAt va w.level = w.vaPrefix := by
      simp only [Hw.WalkEntry.covers, Bool.and_eq_true, beq_iff_eq] at hcov
      exact hcov.2.symm
    exact ⟨hl1, hall va hva hpre⟩

/-- Where a walk may start when the walk entries a walk could use link pages with their levels. -/
theorem start_placed (k : Cpu) {s : Shadow.State} (hroot : k.root &&& Hw.ADDR = s.poolIpa)
    {c : Hw.Cache} (hw : ∀ w ∈ c.walks, SeenWalk k w → Placed s w) {va : Word}
    (hva : Hw.inRange va = true) {n : Nat} {t : Word} (hs : Hw.Start c k.root k.asid va n t) :
    n ≤ ROOT ∧ ∃ p, s.HasLevel p (ROOT - n) ∧ t.toNat = s.poolIpa.toNat + p * 4096 := by
  cases hs with
  | root => exact ⟨Nat.zero_le _, 0, Or.inl ⟨rfl, rfl⟩, by rw [hroot]; simp⟩
  | cached w hw' hcov =>
    obtain ⟨hl1, p, hp, ht⟩ := hw w hw' ⟨va, hva, hcov⟩
    exact ⟨hl1, p, hp, ht⟩

/-- A walk from such a start reads the table of the shadow's walk at its last level. -/
theorem walk_read (k : Cpu) {len : Word} {s : Shadow.State} (hinv : Shadow.Inv len s)
    (hroot : k.root &&& Hw.ADDR = s.poolIpa) {pool : Word → Option Word} (hv : PoolView s pool)
    {c : Hw.Cache} (hw : ∀ w ∈ c.walks, SeenWalk k w → WalkOk s w) {va : Word}
    (hva : Hw.inRange va = true) {n : Nat} {t : Word} {n' : Nat} {t' x : Word}
    (hs : Hw.Start c k.root k.asid va n t) (hws : Hw.Walks pool va n t n' t')
    (hrd : Hw.read pool va n' t' = some x) :
    n' ≤ ROOT ∧ ∃ p', s.tableAt (untag va) n' = some p' ∧
      t'.toNat = s.poolIpa.toNat + p' * 4096 ∧ Hw.read s.image va n' t' = some x ∧
      s.load p' (Hw.index va n').toNat = x := by
  obtain ⟨hn, p, hp, ht⟩ := start_ok k hroot hw hva hs
  have hlp := Shadow.State.tableAt_live hinv.core (untag va) n p hn hp
  have hwi := Shadow.walks_view hinv hv hws p hlp.hasLevel hn ht
  obtain ⟨hn', p', hp', ht'⟩ := Shadow.walk_follows hinv.core hwi p hn hp ht
  have hlp' := Shadow.State.tableAt_live hinv.core (untag va) n' p' hn' hp'
  have hri := Shadow.image_read hinv.1.shape (Shadow.live_lt_pages hinv.core hlp') ht' va n'
  have hrp : Hw.read pool va n' t' = some (s.load p' (Hw.index va n').toNat) := hv _ _ hri
  rw [hrp] at hrd
  have hld := Option.some.inj hrd
  exact ⟨hn', p', hp', ht', by rw [hri, hld], hld⟩

/-- A walk from a start at a page with its level reads a page with its level. -/
theorem walk_read_placed (k : Cpu) {len : Word} {s : Shadow.State} (hinv : Shadow.Inv len s)
    (hroot : k.root &&& Hw.ADDR = s.poolIpa) {pool : Word → Option Word} (hv : PoolView s pool)
    {c : Hw.Cache} (hw : ∀ w ∈ c.walks, SeenWalk k w → Placed s w) {va : Word}
    (hva : Hw.inRange va = true) {n : Nat} {t : Word} {n' : Nat} {t' x : Word}
    (hs : Hw.Start c k.root k.asid va n t) (hws : Hw.Walks pool va n t n' t')
    (hrd : Hw.read pool va n' t' = some x) :
    n' ≤ ROOT ∧ ∃ p', s.HasLevel p' (ROOT - n') ∧ p' < s.pages ∧
      t'.toNat = s.poolIpa.toNat + p' * 4096 ∧ s.load p' (Hw.index va n').toNat = x := by
  obtain ⟨hn, p, hp, ht⟩ := start_placed k hroot hw hva hs
  have hwi := Shadow.walks_view hinv hv hws p hp hn ht
  obtain ⟨p', hp', hpp', -, hn', ht'⟩ :=
    Shadow.walks_safe hinv.1.shape hinv.walkSafe hwi p hp hn ht
  have hri := Shadow.image_read hinv.1.shape hpp' ht' va n'
  have hrp : Hw.read pool va n' t' = some (s.load p' (Hw.index va n').toNat) := hv _ _ hri
  rw [hrp] at hrd
  exact ⟨hn', p', hp', hpp', ht', Option.some.inj hrd⟩

/-- When every walk entry a walk could use agrees with the shadow, the CPU's fills add only entries
that agree with it: leaf entries for the shadow's own non-global leaves, walk entries for the
shadow's own tables. -/
theorem fill_ok (k : Cpu) {len : Word} {s : Shadow.State} (hinv : Shadow.Inv len s)
    (hroot : k.root &&& Hw.ADDR = s.poolIpa) {pool : Word → Option Word} (hv : PoolView s pool)
    {c c' : Hw.Cache} (hf : Hw.Fill c pool k.root k.asid c')
    (hw : ∀ w ∈ c.walks, SeenWalk k w → WalkOk s w) :
    (∀ w ∈ c'.walks, SeenWalk k w → WalkOk s w) ∧
    (∀ e ∈ c'.leaves, SeenLeaf k e → e ∈ c.leaves ∨ (LeafOk s e ∧ Hw.global e.desc = false)) := by
  have h3 : ROOT = 3 := rfl
  induction hf with
  | refl => exact ⟨hw, fun e he _ => Or.inl he⟩
  | leaf c₁ va n t n' t' d vpn _ hr hs hws hrd hlf hspan ih =>
    obtain ⟨ihw, ihl⟩ := ih
    refine ⟨ihw, fun e he hse => ?_⟩
    rcases List.mem_cons.mp he with rfl | he
    · right
      obtain ⟨hn', p', hp', ht', hri, -⟩ := walk_read k hinv hroot hv ihw hr hs hws hrd
      obtain ⟨rfl, hty, hct, hg, hleaf⟩ := Shadow.walk_leaf hinv.core hr hn' hp' ht' hri hlf
      have hs0 : Hw.span 3 d = 0 := by simp [Hw.span, hct]
      have hvpn : vpn = Hw.page va := by simpa [hs0] using hspan
      refine ⟨fun va2 hr2 hp2 => ?_, hg⟩
      show s.leafOf (untag va2) = some (Hw.asPage 3 d vpn)
      rw [Hw.asPage_page d vpn hty hct, Shadow.leafOf_page s (hp2.trans hvpn) hr hr2]
      exact hleaf
    · exact ihl e he hse
  | table c₁ va n t n' t' td _ hr hs hws hrd htb ih =>
    obtain ⟨ihw, ihl⟩ := ih
    refine ⟨fun w hw' hsw => ?_, ihl⟩
    rcases List.mem_cons.mp hw' with rfl | hw'
    · obtain ⟨hn', p', hp', -, -, hld⟩ := walk_read k hinv hroot hv ihw hr hs hws hrd
      obtain ⟨hk3, hty⟩ := Shadow.isTable_spec htb
      have hlp' := Shadow.State.tableAt_live hinv.core (untag va) n' p' hn' hp'
      obtain ⟨-, htw, -⟩ := inv_hw_words hinv hlp'.hasLevel (Shadow.hw_index_lt va n')
      have e : ROOT - (ROOT - n') = n' := by omega
      obtain ⟨-, c2, hcl, hc0, hcp, hadd⟩ := htw (by rw [e, hld]; exact htb)
      rw [hld] at hadd
      have hnext : s.tableAt (untag va) (n' + 1) = some c2 := by
        rw [Shadow.State.tableAt_succ, hp', Option.bind_some,
          Shadow.index_untag va (n := n') (by omega), hld]
        exact Shadow.child_of_addr hinv.1.shape hty hadd hc0 hcp
      refine ⟨⟨show n' + 1 ≤ ROOT by omega, c2, (?_ : s.HasLevel c2 (ROOT - (n' + 1))), hadd⟩,
        fun va2 _ hpre => ?_⟩
      · rw [show ROOT - (n' + 1) = ROOT - n' - 1 by omega]
        exact hcl
      · refine ⟨c2, ?_, hadd⟩
        show s.tableAt (untag va2) (n' + 1) = some c2
        rw [Shadow.tableAt_prefix s (n := n') (by omega) hpre]
        exact hnext
    · exact ihw w hw' hsw

/-- When every walk entry a walk could use links a page with its level, the CPU's fills add only
such walk entries, and only leaf entries of its own ASID that are not global. -/
theorem fill_placed (k : Cpu) {len : Word} {s : Shadow.State} (hinv : Shadow.Inv len s)
    (hroot : k.root &&& Hw.ADDR = s.poolIpa) {pool : Word → Option Word} (hv : PoolView s pool)
    {c c' : Hw.Cache} (hf : Hw.Fill c pool k.root k.asid c')
    (hw : ∀ w ∈ c.walks, SeenWalk k w → Placed s w) :
    (∀ w ∈ c'.walks, SeenWalk k w → Placed s w) ∧
    (∀ e ∈ c'.leaves, e ∈ c.leaves ∨ (e.asid = k.asid ∧ Hw.global e.desc = false)) := by
  have h3 : ROOT = 3 := rfl
  induction hf with
  | refl => exact ⟨hw, fun e he => Or.inl he⟩
  | leaf c₁ va n t n' t' d vpn _ hr hs hws hrd hlf _ ih =>
    obtain ⟨ihw, ihl⟩ := ih
    refine ⟨ihw, fun e he => ?_⟩
    rcases List.mem_cons.mp he with rfl | he
    · right
      obtain ⟨hn', p', hp', -, -, hld⟩ := walk_read_placed k hinv hroot hv ihw hr hs hws hrd
      obtain ⟨-, -, hlf'⟩ := inv_hw_words hinv hp' (Shadow.hw_index_lt va n')
      have e : ROOT - (ROOT - n') = n' := by omega
      obtain ⟨-, hg, -⟩ := hlf' (by rw [e, hld]; exact hlf)
      rw [hld] at hg
      exact ⟨rfl, hg⟩
    · exact ihl e he
  | table c₁ va n t n' t' td _ hr hs hws hrd htb ih =>
    obtain ⟨ihw, ihl⟩ := ih
    refine ⟨fun w hw' hsw => ?_, ihl⟩
    rcases List.mem_cons.mp hw' with rfl | hw'
    · obtain ⟨hn', p', hp', -, -, hld⟩ := walk_read_placed k hinv hroot hv ihw hr hs hws hrd
      obtain ⟨hk3, -⟩ := Shadow.isTable_spec htb
      obtain ⟨-, htw, -⟩ := inv_hw_words hinv hp' (Shadow.hw_index_lt va n')
      have e : ROOT - (ROOT - n') = n' := by omega
      obtain ⟨-, c2, hcl, -, -, hadd⟩ := htw (by rw [e, hld]; exact htb)
      rw [hld] at hadd
      refine ⟨show n' + 1 ≤ ROOT by omega, c2, (?_ : s.HasLevel c2 (ROOT - (n' + 1))), hadd⟩
      rw [show ROOT - (n' + 1) = ROOT - n' - 1 by omega]
      exact hcl
    · exact ihw w hw' hsw

/-! The stub at a resume. -/

/-- Every entry EL0 could use agrees with the shadow and no leaf entry is global. -/
def AllOk (k : Cpu) (s : Shadow.State) (c : Hw.Cache) : Prop :=
  (∀ e ∈ c.leaves, SeenLeaf k e → LeafOk s e ∧ Hw.global e.desc = false) ∧
  (∀ w ∈ c.walks, SeenWalk k w → WalkOk s w)

theorem allOk_empty (k : Cpu) (s : Shadow.State) : AllOk k s Hw.Cache.empty :=
  ⟨fun _ h => by simp [Hw.Cache.empty] at h, fun _ h => by simp [Hw.Cache.empty] at h⟩

theorem fill_allOk (k : Cpu) {len : Word} {s : Shadow.State} (hinv : Shadow.Inv len s)
    (hroot : k.root &&& Hw.ADDR = s.poolIpa) {pool : Word → Option Word} (hv : PoolView s pool)
    {c c' : Hw.Cache} (hf : Hw.Fill c pool k.root k.asid c') (h : AllOk k s c) : AllOk k s c' := by
  obtain ⟨hw', hl'⟩ := fill_ok k hinv hroot hv hf h.2
  refine ⟨fun e he hs => ?_, hw'⟩
  rcases hl' e he hs with h1 | h1
  · exact h.1 e h1 hs
  · exact h1

/-- A flush of the VM, entered with TTBR0 walks off: the CPU fills nothing before it, and what it
fills after agrees with the shadow. -/
theorem stub_vm (k : Cpu) {len : Word} {s : Shadow.State} (hinv : Shadow.Inv len s)
    (hroot : k.root &&& Hw.ADDR = s.poolIpa) {c c' : Hw.Cache}
    (hrun : StubRun k s false [.vmalle1is] c c') : AllOk k s c' := by
  cases hrun with
  | cons pool₁ _ _ hrest =>
    cases hrest with
    | nil pool₂ hv₂ hf₂ =>
      have hf : Hw.Fill Hw.Cache.empty pool₂ k.root k.asid c' := hf₂
      exact fill_allOk k hinv hroot hv₂ hf (allOk_empty k s)

/-- A flush of the ASID, when every leaf entry EL0 could use is not global and every walk entry
links a page with its level: what the CPU fills before it is removed, what it fills after agrees
with the shadow. -/
theorem stub_asid (k : Cpu) {len : Word} {s : Shadow.State} (hinv : Shadow.Inv len s)
    (hroot : k.root &&& Hw.ADDR = s.poolIpa) {c c' : Hw.Cache}
    (hrun : StubRun k s true [.aside1is k.asid] c c')
    (hl : ∀ e ∈ c.leaves, SeenLeaf k e → Hw.global e.desc = false)
    (hw : ∀ w ∈ c.walks, SeenWalk k w → Placed s w) : AllOk k s c' := by
  cases hrun with
  | cons pool₁ hv₁ hf₁ hrest =>
    cases hrest with
    | nil pool₂ hv₂ hf₂ =>
      obtain ⟨-, hl₁⟩ := fill_placed k hinv hroot hv₁ hf₁ hw
      refine fill_allOk k hinv hroot hv₂ hf₂ ⟨fun e he hs => ?_, fun w hw' hs => ?_⟩
      · exfalso
        simp only [Hw.apply, List.mem_filter] at he
        obtain ⟨he₁, hkeep⟩ := he
        have hng : Hw.global e.desc = false := by
          rcases hl₁ e he₁ with h | h
          · exact hl e h hs
          · exact h.2
        obtain ⟨va, -, hu⟩ := hs
        simp only [Hw.LeafEntry.usable, hng, Bool.or_false, Bool.and_eq_true, beq_iff_eq] at hu
        simp [hu.2, hng] at hkeep
      · exfalso
        simp only [Hw.apply, List.mem_filter] at hw'
        obtain ⟨-, hkeep⟩ := hw'
        obtain ⟨va, -, hcov⟩ := hs
        simp only [Hw.WalkEntry.covers, Bool.and_eq_true, beq_iff_eq] at hcov
        simp [hcov.1] at hkeep

/-- A page list: each listed page's entries go, the walk entries agree throughout. -/
theorem stub_pages (k : Cpu) {len : Word} {s : Shadow.State} (hinv : Shadow.Inv len s)
    (hroot : k.root &&& Hw.ADDR = s.poolIpa) :
    ∀ (ps : List Word) {c c' : Hw.Cache}, StubRun k s true (ps.map (Tlbi.vae1is k.asid)) c c' →
      (∀ w ∈ c.walks, SeenWalk k w → WalkOk s w) →
      (∀ e ∈ c.leaves, SeenLeaf k e →
        (LeafOk s e ∨ ∃ v ∈ ps, Hw.page v = e.vpn) ∧ Hw.global e.desc = false) →
      AllOk k s c'
  | [], c, c', hrun, hw, hl => by
    rw [List.map_nil] at hrun
    cases hrun with
    | nil pool hv hf =>
      refine fill_allOk k hinv hroot hv hf ⟨fun e he hs => ?_, hw⟩
      obtain ⟨h1 | ⟨v, hv', -⟩, hg⟩ := hl e he hs
      · exact ⟨h1, hg⟩
      · cases hv'
  | v :: ps, c, c', hrun, hw, hl => by
    rw [List.map_cons] at hrun
    cases hrun with
    | cons pool hv hf hrest =>
      obtain ⟨hw₁, hl₁⟩ := fill_ok k hinv hroot hv hf hw
      apply stub_pages k hinv hroot ps hrest
      · intro w hw' hs
        simp only [Hw.apply, List.mem_filter] at hw'
        exact hw₁ w hw'.1 hs
      · intro e he hs
        simp only [Hw.apply, List.mem_filter] at he
        obtain ⟨he₁, hkeep⟩ := he
        rcases hl₁ e he₁ hs with he₀ | ⟨hok, hng⟩
        · obtain ⟨h1 | ⟨v', hv', hpv⟩, hng⟩ := hl e he₀ hs
          · exact ⟨Or.inl h1, hng⟩
          · refine ⟨Or.inr ⟨v', ?_, hpv⟩, hng⟩
            rcases List.mem_cons.mp hv' with rfl | hv'
            · exfalso
              obtain ⟨va, -, hu⟩ := hs
              simp only [Hw.LeafEntry.usable, hng, Bool.or_false, Bool.and_eq_true,
                beq_iff_eq] at hu
              simp [Hw.LeafEntry.usable, hpv, hu.2, hng] at hkeep
            · exact hv'
        · exact ⟨Or.inl hok, hng⟩

/-- The stub's TLB orders for the owed operation, with fills between any two of them while TTBR0
walks are on, leave only entries that agree with the shadow. -/
theorem stub_ok (k : Cpu) {len : Word} {s : Shadow.State} (hinv : Shadow.Inv len s)
    (hroot : k.root &&& Hw.ADDR = s.poolIpa) {O : TlbOp} {c c' : Hw.Cache}
    (hl : ∀ e ∈ c.leaves, SeenLeaf k e →
      (LeafOk s e ∨ O.Hits e) ∧ (Hw.global e.desc = false ∨ O = .vm))
    (hw : ∀ w ∈ c.walks, SeenWalk k w → (WalkOk s w ∨ O.Wide) ∧ (Placed s w ∨ O = .vm))
    (hrun : StubRun k s (!(Tlb.words O).vmFlush) (Stub.entry (Tlb.words O) k.asid) c c') :
    AllOk k s c' := by
  have hasid : O ≠ .vm → StubRun k s true [.aside1is k.asid] c c' → AllOk k s c' := fun hne hr =>
    stub_asid k hinv hroot hr
      (fun e he hs => ((hl e he hs).2).resolve_right hne)
      (fun w hw' hs => ((hw w hw' hs).2).resolve_right hne)
  cases O with
  | none =>
    have he : Stub.entry (Tlb.words .none) k.asid = ([] : List Word).map (Tlbi.vae1is k.asid) :=
      rfl
    rw [he] at hrun
    exact stub_pages k hinv hroot [] hrun (fun w hw' hs => ((hw w hw' hs).1).resolve_right id)
      (fun e he hs => ⟨Or.inl (((hl e he hs).1).resolve_right id),
        ((hl e he hs).2).resolve_right (by intro h; cases h)⟩)
  | vm => exact stub_vm k hinv hroot hrun
  | asid => exact hasid (by intro h; cases h) hrun
  | pages p =>
    by_cases hp : p.length > Tlb.MAX_PAGES
    · have hw' : Tlb.words (.pages p) = ⟨false, true, []⟩ := ite_eq_left hp
      rw [hw'] at hrun
      exact hasid (by intro h; cases h) hrun
    · have hw' : Tlb.words (.pages p) = ⟨false, false, p⟩ := ite_eq_right hp
      have he : Stub.entry ⟨false, false, p⟩ k.asid = p.map (Tlbi.vae1is k.asid) := by
        simp [Stub.entry, hp]
      rw [hw', he] at hrun
      exact stub_pages k hinv hroot p hrun (fun w hw' hs => ((hw w hw' hs).1).resolve_right id)
        (fun e he hs => ⟨(hl e he hs).1, ((hl e he hs).2).resolve_right (by intro h; cases h)⟩)

/-- The CPU's fills add walk entries of its own ASID only. -/
theorem fill_walks_own {pool : Word → Option Word} {root asid : Word} {c c' : Hw.Cache}
    (hf : Hw.Fill c pool root asid c') : ∀ w ∈ c'.walks, w ∈ c.walks ∨ w.asid = asid := by
  induction hf with
  | refl => exact fun w hw => Or.inl hw
  | leaf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | table _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inr rfl
    · exact ih w hw

/-- What the stub's run adds to the cache: entries of the CPU's own ASID and no global leaf entry,
when every walk entry the CPU could start from links a page with its level while TTBR0 walks are
on. -/
theorem stub_own (k : Cpu) {len : Word} {s : Shadow.State} (hinv : Shadow.Inv len s)
    (hroot : k.root &&& Hw.ADDR = s.poolIpa) {on : Bool} {ops : List Tlbi} {c c' : Hw.Cache}
    (hrun : StubRun k s on ops c c')
    (hw : on = true → ∀ w ∈ c.walks, SeenWalk k w → Placed s w) :
    (∀ e ∈ c'.leaves, e ∈ c.leaves ∨ (e.asid = k.asid ∧ Hw.global e.desc = false)) ∧
    (∀ w ∈ c'.walks, w ∈ c.walks ∨ w.asid = k.asid) := by
  have step : ∀ {on : Bool} {c c₁ : Hw.Cache} {pool : Word → Option Word}, PoolView s pool →
      Hw.FillIf on c pool k.root k.asid c₁ →
      (on = true → ∀ w ∈ c.walks, SeenWalk k w → Placed s w) →
      (∀ e ∈ c₁.leaves, e ∈ c.leaves ∨ (e.asid = k.asid ∧ Hw.global e.desc = false)) ∧
      (∀ w ∈ c₁.walks, w ∈ c.walks ∨ w.asid = k.asid) ∧
      (on = true → ∀ w ∈ c₁.walks, SeenWalk k w → Placed s w) := by
    intro on c c₁ pool hv hf hw
    cases on with
    | false =>
      have h : c₁ = c := hf
      subst h
      exact ⟨fun e he => Or.inl he, fun w hw' => Or.inl hw', fun h => by cases h⟩
    | true =>
      have hf' : Hw.Fill c pool k.root k.asid c₁ := hf
      obtain ⟨hw₁, hl₁⟩ := fill_placed k hinv hroot hv hf' (hw rfl)
      exact ⟨hl₁, fill_walks_own hf', fun _ => hw₁⟩
  induction hrun with
  | nil pool hv hf =>
    obtain ⟨hl, hw', -⟩ := step hv hf hw
    exact ⟨hl, hw'⟩
  | @cons on op ops c c₁ c' pool hv hf _ ih =>
    obtain ⟨hl₁, hw₁, hp₁⟩ := step hv hf hw
    have hp₂ : walksAfter on op = true →
        ∀ w ∈ (Hw.apply op c₁).walks, SeenWalk k w → Placed s w := by
      intro hon w hw' hsw
      cases op with
      | vmalle1is => simp [Hw.apply, Hw.Cache.empty] at hw'
      | aside1is a => exact hp₁ hon w ((Hw.apply_sub _ c₁).2 w hw') hsw
      | vae1is a v => exact hp₁ hon w ((Hw.apply_sub _ c₁).2 w hw') hsw
    obtain ⟨hl₂, hw₂⟩ := ih hp₂
    refine ⟨fun e he => ?_, fun w hw' => ?_⟩
    · rcases hl₂ e he with h | h
      · exact hl₁ e ((Hw.apply_sub op c₁).1 e h)
      · exact Or.inr h
    · rcases hw₂ w hw' with h | h
      · exact hw₁ w ((Hw.apply_sub op c₁).2 w h)
      · exact Or.inr h

/-! `Good` holds from the start and every step keeps it. -/

theorem cons_split {α : Type} {ev x : α} {hist newer older : List α}
    (h : ev :: hist = newer ++ x :: older) :
    (newer = [] ∧ ev = x ∧ hist = older) ∨ ∃ n', newer = ev :: n' ∧ hist = n' ++ x :: older := by
  cases newer with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at h
    exact Or.inl ⟨rfl, h.1, h.2⟩
  | cons y t =>
    simp only [List.cons_append, List.cons.injEq] at h
    exact Or.inr ⟨t, by rw [h.1], h.2⟩

theorem Prov.cons {hist : List Event} {va d : Word} (h : Prov hist va d) {ev : Event}
    (hne : ¬ ev.Takes va) : Prov (ev :: hist) va d := by
  obtain ⟨newer, len, ms, rd, pgd, older, e, hh, hrd, hwk, hat, hnt⟩ := h
  refine ⟨ev :: newer, len, ms, rd, pgd, older, e, by rw [hh]; rfl, hrd, hwk, hat, ?_⟩
  intro ev' hev
  rcases List.mem_cons.mp hev with rfl | hev
  · exact hne
  · exact hnt ev' hev

theorem legal_cons {hist : List Event} {ev : Event} (hev : ∀ va a pa, ev ≠ .access va a pa)
    (h : ∀ newer va a pa older, hist = newer ++ Event.access va a pa :: older →
      Legal older va a pa) :
    ∀ newer va a pa older, ev :: hist = newer ++ Event.access va a pa :: older →
      Legal older va a pa := by
  intro newer va a pa older hh
  rcases cons_split hh with ⟨-, he, -⟩ | ⟨n', -, hh'⟩
  · exact absurd he (hev va a pa)
  · exact h n' va a pa older hh'

theorem Good.allOk {k : Cpu} {st : State} (hg : Good k st) (hrun : st.running = true) :
    AllOk k st.shadow st.cache := by
  have hnone := hg.idle hrun
  refine ⟨fun e he hs => ?_, fun w hw' hs => ?_⟩
  · have h := hg.leaves e he hs
    rw [hnone] at h
    exact ⟨h.1.resolve_right id, h.2.resolve_right (by intro h; cases h)⟩
  · have h := (hg.walks w hw' hs).1
    rw [hnone] at h
    exact h.resolve_right id

theorem Good.root {k : Cpu} {st : State} (hg : Good k st) :
    k.root &&& Hw.ADDR = st.shadow.poolIpa := by
  rw [hg.ipa]
  exact k.root_addr

/-- While EL0 runs, what the CPU translates a user address with is the shadow's leaf for it. -/
theorem Good.fetch {k : Cpu} {st : State} (hg : Good k st) (hrun : st.running = true)
    {pool : Word → Option Word} (hv : PoolView st.shadow pool) {va d : Word}
    (hf : Hw.Fetch st.cache pool k.root k.asid va d) : st.shadow.leafOf (untag va) = some d := by
  have hall := hg.allOk hrun
  cases hf with
  | hit e hr he hu =>
    have hpg : Hw.page va = e.vpn := by
      simp only [Hw.LeafEntry.usable, Bool.and_eq_true, beq_iff_eq] at hu
      exact hu.1.symm
    exact (hall.1 e he ⟨va, hr, hu⟩).1 va hr hpg
  | walk n t n' t' l hr hs hws hrd hlf =>
    obtain ⟨hn', p', hp', ht', hri, -⟩ := walk_read k hg.inv hg.root hv hall.2 hr hs hws hrd
    obtain ⟨rfl, h3, hct, -, hleaf⟩ := Shadow.walk_leaf hg.inv.core hr hn' hp' ht' hri hlf
    rw [Hw.asPage_page l _ h3 hct]
    exact hleaf

theorem good_fresh (k : Cpu) (len : Word) (mem : Word → Word) (old : Array (Array Word))
    (c : Hw.Cache) (hist : List Event) (hsize : old.size = k.pages)
    (hrows : ∀ q ∈ old, q.size = ENTRIES)
    (hlegal : ∀ newer va a pa older, hist = newer ++ Event.access va a pa :: older →
      Legal older va a pa) :
    Good k (State.fresh k len mem old c hist) := by
  have hnew := (inv_new len k.poolIpa k.pages old k.pages_gt hsize hrows k.ipa_aligned
    k.ipa_end).1
  have hvm : (State.fresh k len mem old c hist).owed = .vm := owed_vm (Or.inl rfl)
  refine ⟨hnew, rfl, rfl, (fun h => by cases h), fun e _ _ => ?_, fun w _ _ => ?_,
    fun va d h => ?_, legal_cons (fun _ _ _ h => by cases h) hlegal⟩
  · rw [hvm]
    exact ⟨Or.inr trivial, Or.inr rfl⟩
  · rw [hvm]
    exact ⟨Or.inr trivial, Or.inr rfl⟩
  · exfalso
    have hz : ∀ j, (State.fresh k len mem old c hist).shadow.load 0 j = 0 := fun j => by
      show (({ Shadow.new k.pages k.poolIpa with pool := old } : Shadow.State).zero 0).load 0 j = 0
      rw [Shadow.State.load_zero, ite_eq_left rfl]
    have h' : (State.fresh k len mem old c hist).shadow.leafOf va = some d := h
    rw [Shadow.noLeaf_of_root hz va] at h'
    cases h'

/-- A host step keeps `Good` when it changes the shadow as a fill or a clear does. -/
theorem good_host {k : Cpu} {st st' : State} (hg : Good k st)
    (hrun' : st'.running = false) (hcache : st'.cache = st.cache) (hlen : st'.len = st.len)
    {op : TlbOp} (hpend : st'.pending = Tlb.merge st.pending op)
    (hinv' : Shadow.Inv st.len st'.shadow)
    (hipa : st'.shadow.poolIpa = st.shadow.poolIpa) (hpages : st'.shadow.pages = st.shadow.pages)
    (hleaf : ∀ va d, st.shadow.leafOf va = some d → st'.shadow.leafOf va = some d ∨
      op.Covers va ∨ st'.shadow.dropped = true ∨ st'.shadow.relevelled = true)
    (htab : ∀ va n p, n ≤ ROOT → st.shadow.tableAt va n = some p →
      st'.shadow.tableAt va n = some p ∨ op.Wide ∨ st'.shadow.dropped = true ∨
        st'.shadow.relevelled = true)
    (hlev : ∀ p l, st.shadow.HasLevel p l → st'.shadow.HasLevel p l ∨
      st'.shadow.relevelled = true)
    (hdr : st.shadow.dropped = true → st'.shadow.dropped = true)
    (hrl : st.shadow.relevelled = true → st'.shadow.relevelled = true)
    (hprov : ∀ va d, st'.shadow.leafOf va = some d → Prov st'.hist va d)
    (hlegal : ∀ newer va a pa older, st'.hist = newer ++ Event.access va a pa :: older →
      Legal older va a pa) : Good k st' := by
  obtain ⟨hl', hw'⟩ := host_cache k hipa hleaf htab hlev hdr hrl hg.leaves hg.walks
  refine ⟨by rw [hlen]; exact hinv', by rw [hipa]; exact hg.ipa, by rw [hpages]; exact hg.pages,
    (fun h => by rw [hrun'] at h; cases h), ?_, ?_, hprov, hlegal⟩
  · rw [hcache]
    unfold State.owed
    rw [hpend]
    exact hl'
  · rw [hcache]
    unfold State.owed
    rw [hpend]
    exact hw'

/-- The leaves, tables and levels of the shadow after a clear of the whole tree. -/
theorem clearAll_host {len : Word} {s s' : Shadow.State} {op : TlbOp} (hinv : Shadow.Inv len s)
    (hc : Shadow.clearAll s = (s', op)) :
    Shadow.Inv len s' ∧ s'.poolIpa = s.poolIpa ∧ s'.pages = s.pages ∧
    (∀ va d, s.leafOf va = some d → s'.leafOf va = some d ∨ op.Covers va ∨
      s'.dropped = true ∨ s'.relevelled = true) ∧
    (∀ va n p, n ≤ ROOT → s.tableAt va n = some p →
      s'.tableAt va n = some p ∨ op.Wide ∨ s'.dropped = true ∨ s'.relevelled = true) ∧
    (∀ p l, s.HasLevel p l → s'.HasLevel p l ∨ s'.relevelled = true) ∧
    (s.dropped = true → s'.dropped = true) ∧ (s.relevelled = true → s'.relevelled = true) ∧
    ∀ va, s'.leafOf va = none := by
  obtain ⟨hinv', hlev, -⟩ := inv_clearAll hinv hc
  obtain ⟨hcl, hct, hdr, hrl⟩ := coverage_clearAll hinv hc
  have hs' : s' = (Shadow.clearAll s).1 := by rw [hc]
  obtain ⟨-, -, -, -, hipa, hpages, -⟩ := Shadow.clearAll_spec hinv.core
  refine ⟨hinv', by rw [hs']; exact hipa, by rw [hs']; exact hpages, fun va d h => ?_,
    fun va n p hn h => ?_, fun p l h => Or.inl ((hlev p l).mpr h), fun h => by rw [hdr]; exact h,
    fun h => by rw [hrl]; exact h, fun va => by rw [hs']; exact Shadow.clearAll_noLeaf hinv.core va⟩
  · rcases hcl va d h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rcases hct va n p hn h with h | h
    · exact Or.inl h
    · rw [h]
      exact Or.inr (Or.inl trivial)

/-- The leaves, tables and levels of the shadow after a range clear. -/
theorem clearRange_host {len : Word} {s s' : Shadow.State} {op : TlbOp} (b e : Word)
    (hinv : Shadow.Inv len s) (hc : Shadow.clearRange b e s = (s', op)) :
    Shadow.Inv len s' ∧ s'.poolIpa = s.poolIpa ∧ s'.pages = s.pages ∧
    (∀ va d, s.leafOf va = some d → s'.leafOf va = some d ∨ op.Covers va ∨
      s'.dropped = true ∨ s'.relevelled = true) ∧
    (∀ va n p, n ≤ ROOT → s.tableAt va n = some p →
      s'.tableAt va n = some p ∨ op.Wide ∨ s'.dropped = true ∨ s'.relevelled = true) ∧
    (∀ p l, s.HasLevel p l → s'.HasLevel p l ∨ s'.relevelled = true) ∧
    (s.dropped = true → s'.dropped = true) ∧ (s.relevelled = true → s'.relevelled = true) ∧
    ∀ va d, s'.leafOf va = some d → s.leafOf va = some d := by
  obtain ⟨hinv', hlev, -⟩ := inv_clearRange b e hinv hc
  obtain ⟨hcl, htb, hdr, hrl⟩ := coverage_clearRange b e hinv hc
  obtain ⟨-, hpo, -⟩ := Shadow.clearRange_spec b e hinv hc
  have hs' : s' = (Shadow.clearRange b e s).1 := by rw [hc]
  refine ⟨hinv', hpo.1, hpo.2.1, fun va d h => ?_, fun va n p hn h => ?_,
    fun p l h => Or.inl ((hlev p l).mpr h), fun h => by rw [hdr]; exact h,
    fun h => by rw [hrl]; exact h, fun va d h => ?_⟩
  · rcases hcl va d h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · exact Or.inl (by rw [htb va n hn]; exact h)
  · rw [hs'] at h
    exact Shadow.clearRange_back hinv b e h

/-- Every step of the CPU's own keeps `Good`. -/
theorem good_own {k : Cpu} {st st' : State} (hg : Good k st) (hs : Own k st st') :
    Good k st' := by
  cases hs with
  | @fill pgd va a ms rd s' r hrun _ hrd hf =>
    obtain ⟨hinv', hkept⟩ := inv_fill (memOf st.len rd) pgd va a hg.inv hf
    obtain ⟨hipa', hpages', -⟩ := fill_frame (memOf st.len rd) pgd va a hg.inv hf
    obtain ⟨hcl, hct, hdr, hrl, -, -⟩ := coverage_fill (memOf st.len rd) pgd va a hg.inv hf
    refine good_host hg hrun rfl rfl (op := upgradeOp r) rfl hinv' hipa' hpages' ?_ ?_ ?_ hdr hrl
      ?_ (legal_cons (fun _ _ _ h => by cases h) hg.legal)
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
    · intro p l h
      rcases hkept p l h with h | ⟨h, -⟩
      · exact Or.inl h
      · exact Or.inr h
    · intro va' d hd
      rcases Shadow.fill_prov rd pgd va a hg.inv hf va' d hd with h | ⟨e, hwk, hat⟩
      · exact (hg.prov va' d h).cons id
      · exact ⟨[], st.len, st.mem :: ms, rd, pgd, st.hist, e, rfl, hrd, hwk, hat,
          fun _ h => by cases h⟩
  | @flush b e s' op hrun hc =>
    by_cases he0 : e = 0
    · rw [ite_eq_left he0] at hc
      obtain ⟨hinv', hipa', hpages', hcl, hct, hlev, hdr, hrl, hnone⟩ := clearAll_host hg.inv hc
      refine good_host hg hrun rfl rfl rfl hinv' hipa' hpages' hcl hct hlev hdr hrl ?_
        (legal_cons (fun _ _ _ h => by cases h) hg.legal)
      intro va d h
      have h' : s'.leafOf va = some d := h
      rw [hnone] at h'
      cases h'
    · rw [ite_eq_right he0] at hc
      obtain ⟨hinv', hipa', hpages', hcl, hct, hlev, hdr, hrl, hback⟩ :=
        clearRange_host b e hg.inv hc
      refine good_host hg hrun rfl rfl rfl hinv' hipa' hpages' hcl hct hlev hdr hrl ?_
        (legal_cons (fun _ _ _ h => by cases h) hg.legal)
      intro va d h
      have h' : s'.leafOf va = some d := h
      refine (hg.prov va d (hback va d h')).cons ?_
      rintro (h0 | ⟨hbe, hlo, hhi⟩)
      · exact he0 h0
      · obtain ⟨hva, -⟩ := Shadow.State.leafOf_eq_some h'
        have hs' : s' = (Shadow.clearRange b e st.shadow).1 := by rw [hc]
        rw [hs', Shadow.clearRange_clears hg.inv hva hbe hlo hhi] at h'
        cases h'
  | @setPgd pgd s' op hrun hc =>
    obtain ⟨hinv', hipa', hpages', hcl, hct, hlev, hdr, hrl, hnone⟩ := clearAll_host hg.inv hc
    refine good_host hg hrun rfl rfl rfl hinv' hipa' hpages' hcl hct hlev hdr hrl ?_
      (legal_cons (fun _ _ _ h => by cases h) hg.legal)
    intro va d h
    have h' : s'.leafOf va = some d := h
    rw [hnone] at h'
    cases h'
  | @trimCode b e s' op hrun hc =>
    obtain ⟨hinv', hipa', hpages', hcl, hct, hlev, hdr, hrl, hback⟩ :=
      clearRange_host b e hg.inv hc
    exact good_host hg hrun rfl rfl rfl hinv' hipa' hpages' hcl hct hlev hdr hrl
      (fun va d h => hg.prov va d (hback va d h)) hg.legal
  | @reset len mem _ =>
    have hsh := hg.inv.1.shape
    exact good_fresh k len mem st.shadow.pool st.cache st.hist
      (by rw [hsh.poolSize, hg.pages])
      (fun q hq => by
        obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem hq
        exact hsh.pageSize i hi)
      hg.legal
  | @kernelWrite mem =>
    exact ⟨hg.inv, hg.ipa, hg.pages, hg.idle, hg.leaves, hg.walks, hg.prov, hg.legal⟩
  | @enter c _ hstub =>
    have hall := stub_ok k hg.inv hg.root hg.leaves hg.walks hstub
    refine ⟨(inv_takePending hg.inv).1, hg.ipa, hg.pages, fun _ => rfl, fun e he hs => ?_,
      fun w hw' hs => ?_, hg.prov, hg.legal⟩
    · obtain ⟨hok, hng⟩ := hall.1 e he hs
      exact ⟨Or.inl hok, Or.inl hng⟩
    · obtain ⟨hpl, hwk⟩ := hall.2 w hw' hs
      refine ⟨Or.inl ⟨hpl, fun va hva hpre => ?_⟩, Or.inl hpl⟩
      obtain ⟨p, hp, ht⟩ := hwk va hva hpre
      exact ⟨p, (Shadow.tableAt_takePending _ _ _).trans hp, ht⟩
  | @hwFill pool c hrun hv hf =>
    have hall := fill_allOk k hg.inv hg.root hv hf (hg.allOk hrun)
    refine ⟨hg.inv, hg.ipa, hg.pages, hg.idle, fun e he hs => ?_, fun w hw' hs => ?_, hg.prov,
      hg.legal⟩
    · obtain ⟨hok, hng⟩ := hall.1 e he hs
      exact ⟨Or.inl hok, Or.inl hng⟩
    · exact ⟨Or.inl (hall.2 w hw' hs), Or.inl (hall.2 w hw' hs).1⟩
  | @exit _ =>
    exact ⟨hg.inv, hg.ipa, hg.pages, (fun h => by cases h), hg.leaves, hg.walks, hg.prov, hg.legal⟩
  | @access pool va d a hrun hv hf hal =>
    refine ⟨hg.inv, hg.ipa, hg.pages, hg.idle, hg.leaves, hg.walks,
      fun va' d' h => (hg.prov va' d' h).cons id, ?_⟩
    intro newer va' a' pa older hh
    rcases cons_split hh with ⟨-, he, hold⟩ | ⟨n', -, hh'⟩
    · injection he with h1 h2 h3
      subst h1 h2 h3 hold
      obtain ⟨mid, len, ms, rd, pgd, oldest, e, hh2, hrd, hwk, hat, hnt⟩ :=
        hg.prov _ _ (hg.fetch hrun hv hf)
      exact ⟨mid, len, ms, rd, pgd, oldest, e, hh2, hrd, hwk, (l1_rights len e d a hat hal).2,
        (l1_inside len e d hat).1.symm, hnt⟩
    · exact hg.legal n' va' a' pa older hh'

/-- Every step keeps `Good`. -/
theorem good_step {k : Cpu} {st st' : State} (hg : Good k st) (hs : Step k st st') :
    Good k st' := by
  cases hs with
  | own h => exact good_own hg h
  | @others c hleav hwalk =>
    refine ⟨hg.inv, hg.ipa, hg.pages, hg.idle, fun e he hs => ?_, fun w hw' hs => ?_, hg.prov,
      hg.legal⟩
    · rcases hleav e he with h | h
      · exact hg.leaves e h hs
      · exact absurd hs h
    · rcases hwalk w hw' with h | h
      · exact hg.walks w h hs
      · exact absurd hs h

/-- Every reachable state is `Good`. -/
theorem reach_good {k : Cpu} {st : State} (h : Reach k st) : Good k st := by
  induction h with
  | init len mem old c hsize hrows =>
    exact good_fresh k len mem old c [] hsize hrows (fun newer _ _ _ _ hh => by simp at hh)
  | step _ hs ih => exact good_step ih hs

theorem words_vm {O : TlbOp} (h : (Tlb.words O).vmFlush = false) : O ≠ .vm := by
  rintro rfl
  cases h

/-- What a CPU's own step adds to the cache the lane's CPUs share: entries of its own ASID and no
global leaf entry. While its TTBR0 walks are on, every walk entry it could start from links a pool
page with its level: it runs with nothing owed, and it enters with walks on only when no flush of
the VM is owed; one that owes it enters with walks off and turns them on after that flush. That
walks off also stops walks from walk entries cached before is assumption 3h in docs/wall.md. -/
theorem own_new {k : Cpu} {st st' : State} (hg : Good k st) (hs : Own k st st') :
    (∀ e ∈ st'.cache.leaves, e ∈ st.cache.leaves ∨ (e.asid = k.asid ∧ Hw.global e.desc = false)) ∧
    (∀ w ∈ st'.cache.walks, w ∈ st.cache.walks ∨ w.asid = k.asid) := by
  cases hs with
  | enter _ hstub =>
    refine stub_own k hg.inv hg.root hstub
      (fun hon w hw hsw => ((hg.walks w hw hsw).2).resolve_right (words_vm ?_))
    simpa using hon
  | hwFill pool hrun hv hf =>
    have hidle := hg.idle hrun
    obtain ⟨-, hl⟩ := fill_placed k hg.inv hg.root hv hf
      (fun w hw hsw => ((hg.walks w hw hsw).2).resolve_right (by rw [hidle]; intro h; cases h))
    exact ⟨hl, fill_walks_own hf⟩
  | _ => exact ⟨fun e he => Or.inl he, fun w hw => Or.inl hw⟩

end Sys

end Wall
