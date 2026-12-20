-- SPDX-License-Identifier: MIT
-- Copyright (C) 2026 unkernel contributors

import Wall.System

/-!
Layer 3: the shadow and the TLBs over time, for one CPU of the lane in exit mode (`Wall/System.lean`
models it: the host changes the CPU's shadow only while its vCPU is stopped).

- L3.e No stale access (`l3_no_stale`): while the vCPU runs, whatever the CPU translates a user
  address with is the shadow's current leaf for it.
- L3.f Remap and reset (`l3_remap_reset`): a CPU made anew (`Runner::new`, after a remap too) has no
  leaf and owes a flush of the VM, which stays owed until the stub runs it at the next entry.
- L3.g The legal TLB statement (`l3_legal_tlb`): every access EL0 made was allowed, to the same page,
  by kwemu's walk of the kernel's tables as a fill read them, with no flush of the address and no
  switch of address space on this CPU since.

Each theorem holds for every state the CPU reaches (`Sys.Reach`); the examples at the end run one
CPU through a real trace: a switch of address space, a fill, an entry and an access.
-/

namespace Wall

open Sys

/-- L3.e No stale access. While the CPU's vCPU runs, every page descriptor the CPU may translate a
user address `va` with, from a leaf entry it holds or from a walk that starts at TTBR0's base or below
a walk entry it holds and reads the pool as it is, is the shadow's current leaf for `va`'s untagged
address. So where the shadow has no leaf the access faults, and two entries for one address cannot
disagree. The walk's root is the pool's first page by layer 2 (`l2_ttbr_roots`, through
`Cpu.root_addr`), so nothing about TTBR0 is assumed.

The model has no TTBR1 walk: with T0SZ = T1SZ = 16 and TBI0 = 1 (`l2_registers`), the CPU translates
an EL0 address through TTBR0 when its bits 55 to 48 are zero (`Hw.inRange`) and through TTBR1
otherwise, and TTBR1 gives EL0 no right (`l2_ttbr1_no_el0`). Walk and leaf entries of TTBR1's tables
are entries EL0 can never use, which the model lets the CPU add and drop at any time (`Step.others`).
-/
theorem l3_no_stale (k : Cpu) {st : State} (h : Reach k st) (hrun : st.running = true)
    {pool : Word → Option Word} (hpool : Shadow.PoolView st.shadow pool) {va d : Word}
    (hf : Hw.Fetch st.cache pool k.root k.asid va d) :
    st.shadow.leafOf (untag va) = some d :=
  (reach_good h).fetch hrun hpool hf

/-- L3.f Remap and reset. A CPU made anew, over any memory and over its pool's old words, with
whatever the TLBs still hold: its shadow has no leaf, and it owes a flush of the VM (`Runner::new`'s
pending operation). While it is stopped, every step keeps that flush owed; the entry's stub runs it,
so when EL0 runs the CPU holds only entries it filled after the flush, from the current pool. A
remap needs every CPU of the lane gone first (`Lane::remap`), so after a remap every CPU is made
anew. -/
theorem l3_remap_reset (k : Cpu) :
    (∀ len mem old c hist va,
      (State.fresh k len mem old c hist).shadow.leafOf va = none ∧
        (State.fresh k len mem old c hist).pending = .vm) ∧
    ∀ st st', Step k st st' → st.running = false → st.pending = .vm →
      (st'.running = false ∧ st'.pending = .vm) ∨
      (st'.running = true ∧ ∃ pool, Shadow.PoolView st.shadow pool ∧
        Hw.Fill Hw.Cache.empty pool k.root k.asid st'.cache) := by
  refine ⟨fun len mem old c hist va => ⟨Shadow.noLeaf_of_root (fun j => ?_) va, rfl⟩,
    fun st st' hs hrun hvm => ?_⟩
  · show (({ Shadow.new k.pages k.poolIpa with pool := old } : Shadow.State).zero 0).load 0 j = 0
    rw [Shadow.State.load_zero, ite_eq_left rfl]
  cases hs with
  | fill => exact Or.inl ⟨hrun, vm_merge (Or.inl hvm)⟩
  | flush => exact Or.inl ⟨hrun, vm_merge (Or.inl hvm)⟩
  | setPgd => exact Or.inl ⟨hrun, vm_merge (Or.inl hvm)⟩
  | trimCode => exact Or.inl ⟨hrun, vm_merge (Or.inl hvm)⟩
  | reset => exact Or.inl ⟨rfl, rfl⟩
  | kernelWrite => exact Or.inl ⟨hrun, hvm⟩
  | @enter c _ hstub =>
    have ho : st.owed = .vm := owed_vm (Or.inl hvm)
    rw [ho] at hstub
    have hstub' : StubRun k st.shadow [.vmalle1is] st.cache c := hstub
    cases hstub' with
    | cons _ _ _ hrest =>
      cases hrest with
      | nil pool hv hf => exact Or.inr ⟨rfl, pool, hv, hf⟩
  | hwFill _ h => exact absurd (h.symm.trans hrun) (by decide)
  | exit h => exact absurd (h.symm.trans hrun) (by decide)
  | access _ h => exact absurd (h.symm.trans hrun) (by decide)
  | others => exact Or.inl ⟨hrun, hvm⟩

/-- L3.g The legal TLB statement. Every access EL0 made, at the untagged address `va`, for `a`,
reaching the physical page `pa`: some earlier fill read the kernel's tables, each table word at
some moment during the fill (one 64-bit read per entry), and kwemu's walk of what it read ends on a
PTE that allows `a` and points at `pa`; and nothing on this CPU since that fill flushed `va`'s page,
flushed everything, switched address space or reset the CPU. With layer 1 this is kwemu's own rule
for its software TLB. -/
theorem l3_legal_tlb (k : Cpu) {st : State} (h : Reach k st) :
    ∀ newer va a pa older, st.hist = newer ++ Event.access va a pa :: older →
      Legal older va a pa :=
  (reach_good h).legal

/-- Where the shadow has no leaf for an address, the running CPU translates it with nothing: the
access faults. -/
example (k : Cpu) {st : State} (h : Reach k st) (hrun : st.running = true)
    {pool : Word → Option Word} (hpool : Shadow.PoolView st.shadow pool) {va : Word}
    (hnone : st.shadow.leafOf (untag va) = none) (d : Word) :
    ¬ Hw.Fetch st.cache pool k.root k.asid va d := fun hf => by
  rw [l3_no_stale k h hrun hpool hf] at hnone
  cases hnone

/-! A trace of one CPU: CPU 0 of one, with a shadow pool of four pages (`Shadow::new` needs more
pages than levels). The kernel's memory of 32 KiB holds tables at 0, 0x1000, 0x2000 and 0x3000 that
map the user page at 0x40_0000 to the page at 0x4000 with PTE 0x10d7 (page 4 with V, R, W, U, A
and D). The kernel switches to those tables, the CPU fills 0x40_0000 for a read, enters, and EL0
reads the page through a walk from TTBR0's base. -/

namespace L3Example

def cpu : Cpu := ⟨1, 0, 4, by decide, by decide, by decide, by decide⟩

def len : Word := 0x8000

def word (a : Word) : Word :=
  if a = 0 then 0x401 else if a = 0x1000 then 0x801 else if a = 0x2010 then 0xc01
  else if a = 0x3000 then 0x10d7 else 0

def va : Word := 0x40_0000

/-- The shadow leaf for PTE 0x10d7: page 0x4000, EL0 read-write, UXN and PXN, nG, AF. -/
def leaf : Word := 0x0060_0000_0000_4f43

/-- The table descriptor `table_desc` builds for pool page `c`. -/
def desc (c : Nat) : Word := Fence.poolTableDesc cpu.poolIpa c

abbrev old : Array (Array Word) := Array.replicate 4 (Array.replicate 512 0)

/-- CPU 0 is made, owing a flush of the VM. -/
def st0 : State := State.fresh cpu len word old Hw.Cache.empty []

/-- The kernel switches to the tables at 0. -/
def st1 : State :=
  { st0 with
    shadow := (Shadow.clearAll st0.shadow).1
    pending := Tlb.merge st0.pending (Shadow.clearAll st0.shadow).2
    pgd := some 0
    hist := .switch 0 :: st0.hist }

/-- The fill of 0x40_0000 for a read: it makes the three tables below the root and maps the page. -/
def fillOut : Shadow.State × Shadow.Fill :=
  Shadow.fill (memOf len word) len 0 va .read st1.shadow

def st2 : State :=
  { st1 with
    shadow := fillOut.1
    pending := Tlb.merge st1.pending (upgradeOp fillOut.2)
    hist := .fill len [word] word 0 :: st1.hist }

/-- The entry: the stub flushes the VM, and the CPU fills nothing yet. -/
def st3 : State :=
  { st2 with
    shadow := (Shadow.takePending st2.shadow).1
    pending := .none
    cache := Hw.Cache.empty
    running := true }

/-- EL0 reads 0x40_0000. -/
def st4 : State := { st3 with hist := .access (untag va) .read (leaf &&& Hw.ADDR) :: st3.hist }

theorem reach0 : Reach cpu st0 :=
  .init len word old Hw.Cache.empty (Array.size_replicate ..)
    (fun q hq => by rw [(Array.mem_replicate.mp hq).2, Array.size_replicate]; rfl)

theorem reach1 : Reach cpu st1 := .step reach0 (.setPgd rfl (Prod.eta _).symm)

theorem reach2 : Reach cpu st2 :=
  .step reach1 (.fill (ms := []) rfl rfl (fun _ => ⟨word, List.mem_singleton_self _, rfl⟩)
    (Prod.eta _).symm)

theorem pending2 : st2.pending = .vm := by
  have h1 : st1.pending = .vm := vm_merge (Or.inl rfl)
  exact vm_merge (Or.inl h1)

theorem stub2 : StubRun cpu st2.shadow (Stub.entry (Tlb.words st2.owed) cpu.asid) st2.cache
    Hw.Cache.empty := by
  rw [show st2.owed = .vm from owed_vm (Or.inl pending2)]
  exact .cons st2.shadow.image (Shadow.PoolView.refl _) .refl
    (.nil st2.shadow.image (Shadow.PoolView.refl _) .refl)

theorem reach3 : Reach cpu st3 := .step reach2 (.enter rfl stub2)

/-- The bits of the walk for 0x40_0000: evaluated by compiled code. -/
theorem bits : Hw.inRange va = true ∧ Hw.isTable 0 (desc 1) = true ∧
    Hw.isTable 1 (desc 2) = true ∧ Hw.isTable 2 (desc 3) = true ∧ Hw.isLeaf 3 leaf = true ∧
    Hw.asPage 3 leaf (Hw.page va) = leaf ∧ (Arm.el0Page leaf).allows .read = true := by
  native_decide

/-- What the pool holds after the fill, read where the walk for 0x40_0000 reads it: evaluated by
compiled code. -/
theorem reads :
    Hw.read st3.shadow.image va 0 (cpu.root &&& Hw.ADDR) = some (desc 1) ∧
    Hw.read st3.shadow.image va 1 (desc 1 &&& Hw.ADDR) = some (desc 2) ∧
    Hw.read st3.shadow.image va 2 (desc 2 &&& Hw.ADDR) = some (desc 3) ∧
    Hw.read st3.shadow.image va 3 (desc 3 &&& Hw.ADDR) = some leaf := by
  native_decide

/-- EL0's translation of 0x40_0000: a walk from TTBR0's base through the pool. -/
theorem fetch3 : Hw.Fetch st3.cache st3.shadow.image cpu.root cpu.asid va leaf :=
  Hw.Fetch.walk_eq 0 (cpu.root &&& Hw.ADDR) 3 (desc 3 &&& Hw.ADDR) leaf bits.1 .root
    (.down 0 _ (desc 1) 3 _ reads.1 bits.2.1
      (.down 1 _ (desc 2) 3 _ reads.2.1 bits.2.2.1
        (.down 2 _ (desc 3) 3 _ reads.2.2.1 bits.2.2.2.1 (.here 3 _))))
    reads.2.2.2 bits.2.2.2.2.1 bits.2.2.2.2.2.1

theorem reach4 : Reach cpu st4 :=
  .step reach3 (.access _ rfl (Shadow.PoolView.refl _) fetch3 bits.2.2.2.2.2.2)

/-- The fill maps the page: a new entry, not executable. -/
example : fillOut.2 = .mapped false := by native_decide

/-- L3.e on the trace: EL0's translation of 0x40_0000 is the shadow's leaf for it. -/
example : st3.shadow.leafOf (untag va) = some leaf :=
  l3_no_stale cpu reach3 rfl (Shadow.PoolView.refl _) fetch3

/-- L3.f on the trace: CPU 0 was made with no leaf and owing a flush of the VM; the switch and the
fill keep that flush owed, and at the entry the stub runs it. -/
example : (st0.shadow.leafOf va = none ∧ st0.pending = .vm) ∧ st2.pending = .vm ∧
    ∃ pool, Shadow.PoolView st2.shadow pool ∧
      Hw.Fill Hw.Cache.empty pool cpu.root cpu.asid st3.cache := by
  refine ⟨(l3_remap_reset cpu).1 len word old Hw.Cache.empty [] va, pending2, ?_⟩
  rcases (l3_remap_reset cpu).2 st2 st3 (.enter rfl stub2) rfl pending2 with ⟨h, -⟩ | ⟨-, h⟩
  · cases h
  · exact h

/-- L3.g on the trace: EL0's read of 0x40_0000 was legal, by the fill before it. -/
example : Legal st3.hist (untag va) .read (leaf &&& Hw.ADDR) :=
  l3_legal_tlb cpu reach4 [] _ _ _ _ rfl

example : leaf &&& Hw.ADDR = 0x4000 := by decide

/-! A fill that re-levels the pool. A five-page shadow over a memory whose tables map 0x40_0000 and
0x60_0000 through one leaf table and 0x4000_0000 through others: fills of 0x40_0000 and 0x60_0000
use every page, a clear of everything frees them to their levels, a fill of 0x40_0000 takes three of
them back, and the fill of 0x4000_0000 then needs a table of a level with no free page while
another level still has one, so it re-levels the pool. It still maps the page (`leafTable_some`),
and the CPU then owes a flush of the VM. -/

def rlWord (a : Word) : Word :=
  if a = 0 then 0x401 else if a = 0x1000 then 0x801 else if a = 0x1008 then 0x1401
  else if a = 0x2010 then 0xc01 else if a = 0x2018 then 0xc01 else if a = 0x3000 then 0x1cd7
  else if a = 0x5000 then 0x1801 else if a = 0x6000 then 0x1cd7 else 0

def rlFill (s : Shadow.State) (v : Word) : Shadow.State × Shadow.Fill :=
  Shadow.fill (memOf len rlWord) len 0 v .read s

def rlBefore : Shadow.State :=
  (rlFill (Shadow.clearAll (rlFill (rlFill (Shadow.new 5 0x4000_0000) 0x40_0000).1
    0x60_0000).1).1 0x40_0000).1

example : (rlFill rlBefore 0x4000_0000).1.relevelled = true ∧
    (rlFill rlBefore 0x4000_0000).2 = .mapped false := by
  native_decide

example (h : (rlFill rlBefore 0x4000_0000).1.relevelled = true) :
    owedOf .none (rlFill rlBefore 0x4000_0000).1 = .vm :=
  owed_vm (Or.inr h)

end L3Example

end Wall
