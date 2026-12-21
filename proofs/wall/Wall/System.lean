-- SPDX-License-Identifier: MIT
-- Copyright (C) 2026 unkernel contributors

import Wall.ShadowFacts
import Wall.Layer2
import Std.Tactic.BVDecide

/-!
One CPU of the lane, and what its TLBs and walk caches hold against its shadow: the parts the
two-vCPU model (`Wall/RingSys.lean`) and its invariant (`Wall/RingGood.lean`) are made of.

`Cpu` gives the CPU's ASID, TTBR0 and pool. `Event` is one thing that happened on the CPU; `Prov`
and `Legal` say what a history of events makes of a leaf and of an access. `owedOf` is the TLB
operation an entry finds pending. `StubRun` is the stub at a resume: the hardware may fill between
any two of its TLB orders. `LeafOk`, `Placed` and `WalkOk` say that a cached entry agrees with the
shadow. The theorems say what the hardware's fills, the stub's orders and the host's clears keep of
that agreement, and that a CPU's fills add only entries of its own ASID and no global leaf.

What fills and clears do to the shadow's leaves is proven in `Wall/ShadowFacts.lean`.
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

/-- The operation the next entry runs: `prepare_entry`'s `merge(pending, take_pending())`. -/
def owedOf (P : TlbOp) (s : Shadow.State) : TlbOp := Tlb.merge P (Shadow.takePending s).2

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
were after any other order. What walks off stops is assumption 3h in docs/wall.md. -/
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

/-! A cached entry agrees with the shadow. -/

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
fills after agrees with the shadow. That walks off also stops walks from walk entries cached before
is assumption 3h in docs/wall.md. -/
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

/-! Histories, and what a clear by the host does to the shadow. -/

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

end Sys

end Wall
