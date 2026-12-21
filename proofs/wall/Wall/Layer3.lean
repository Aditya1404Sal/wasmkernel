-- SPDX-License-Identifier: MIT
-- Copyright (C) 2026 unkernel contributors

import Wall.Smp

/-!
Layer 3: the shadow and the TLBs over time, for the lane's CPUs in exit mode. `Wall/System.lean`
models one CPU (the host changes its shadow only while its vCPU is stopped); `Wall/Smp.lean` puts
the lane's CPUs together over one shared cache, and shows each CPU's view to be a run of the one-CPU
model.

- L3.e No stale access (`l3_no_stale`): while a CPU's vCPU runs, whatever it translates a user
  address with is its shadow's current leaf for it.
- L3.f Remap and reset (`l3_remap_reset`): a CPU made anew (`Runner::new`, after a remap too) has no
  leaf and owes a flush of the VM, which stays owed until the stub runs it at the next entry; that
  entry starts with TTBR0 walks off.
- L3.g The legal TLB statement (`l3_legal_tlb`): every access a CPU's EL0 made was allowed, to the
  same page, by kwemu's walk of the kernel's tables as a fill read them, with no flush of the
  address and no switch of address space on that CPU since.

The examples at the end run CPU 0 of a two-CPU lane through a real trace: a switch of address space,
a fill, an entry and an access.
-/

namespace Wall

open Sys

/-- L3.e No stale access. On a lane of any number of CPUs sharing one cache, while CPU `i`'s vCPU
runs, every page descriptor it may translate a user address `va` with, from a leaf entry the cache
holds or from a walk that starts at TTBR0's base or below a walk entry the cache holds and reads the
pool as it is, is the shadow's current leaf for `va`'s untagged address. So where the shadow has no
leaf the access faults, and two entries for one address cannot disagree. The walk's root is the
pool's first page by layer 2 (`l2_ttbr_roots`, through `Cpu.root_addr`), so nothing about TTBR0 is
assumed.

The other CPUs fill the same cache. A CPU adds only entries of its own ASID and no global leaf
(`Sys.own_new`): every walk it makes with TTBR0 walks on starts at its root or below a walk entry
that links a page of its pool with its level, and an entry that owes a flush of the VM, when walk
entries may not, starts with walks off and turns them on only after that flush. No two CPUs share an
ASID (`l2_asids`), so no CPU uses another's entries (`Smp.reach_view`).

The model has no TTBR1 walk: with T0SZ = T1SZ = 16 and TBI0 = 1 (`l2_registers`), the CPU translates
an EL0 address through TTBR0 when its bits 55 to 48 are zero (`Hw.inRange`), through TTBR1 when bit
55 is set, and gives a Translation fault otherwise; TTBR1 gives EL0 no right (`l2_ttbr1_no_el0`).
Walk and leaf entries of TTBR1's tables serve no user address, and the model lets them come and go
at any time (`Smp.Step.others`). -/
theorem l3_no_stale (K : Smp.Cpus) {L : Smp.State K.n} (h : Smp.Reach K L) (i : Fin K.n)
    (hrun : (L.cpu i).running = true) {pool : Word → Option Word}
    (hpool : Shadow.PoolView (L.cpu i).shadow pool) {va d : Word}
    (hf : Hw.Fetch L.cache pool (K.k i).root (K.k i).asid va d) :
    (L.cpu i).shadow.leafOf (untag va) = some d :=
  (reach_good (Smp.reach_view h i)).fetch hrun hpool hf

/-- L3.f Remap and reset. A CPU made anew, over any memory and over its pool's old words, with
whatever the TLBs still hold: its shadow has no leaf, and it owes a flush of the VM (`Runner::new`'s
pending operation). While it is stopped, every step keeps that flush owed; the entry's stub runs it,
so when EL0 runs the CPU holds only entries it filled after the flush, from the current pool;
before the flush its TTBR0 walks are off (`Own.enter`), so it fills nothing. A remap needs every CPU
of the lane gone first (`Lane::remap`), so after a remap every CPU is made anew (`Smp.fresh`). -/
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
  | own h =>
    cases h with
    | fill => exact Or.inl ⟨hrun, vm_merge (Or.inl hvm)⟩
    | flush => exact Or.inl ⟨hrun, vm_merge (Or.inl hvm)⟩
    | setPgd => exact Or.inl ⟨hrun, vm_merge (Or.inl hvm)⟩
    | trimCode => exact Or.inl ⟨hrun, vm_merge (Or.inl hvm)⟩
    | reset => exact Or.inl ⟨rfl, rfl⟩
    | kernelWrite => exact Or.inl ⟨hrun, hvm⟩
    | @enter c _ hstub =>
      have ho : st.owed = .vm := owed_vm (Or.inl hvm)
      rw [ho] at hstub
      have hstub' : StubRun k st.shadow false [.vmalle1is] st.cache c := hstub
      cases hstub' with
      | cons _ _ _ hrest =>
        cases hrest with
        | nil pool hv hf =>
          have hf' : Hw.Fill Hw.Cache.empty pool k.root k.asid c := hf
          exact Or.inr ⟨rfl, pool, hv, hf'⟩
    | hwFill _ h => exact absurd (h.symm.trans hrun) (by decide)
    | exit h => exact absurd (h.symm.trans hrun) (by decide)
    | access _ h => exact absurd (h.symm.trans hrun) (by decide)
  | others => exact Or.inl ⟨hrun, hvm⟩

/-- L3.g The legal TLB statement. Every access EL0 made, at the untagged address `va`, for `a`,
reaching the physical page `pa`: some earlier fill read the kernel's tables, each table word at
some moment during the fill (one 64-bit read per entry), and kwemu's walk of what it read ends on a
PTE that allows `a` and points at `pa`; and nothing on this CPU since that fill flushed `va`'s page,
flushed everything, switched address space or reset the CPU. With layer 1 this is kwemu's own rule
for its software TLB. It holds for every CPU of the lane (`Smp.reach_view`). -/
theorem l3_legal_tlb (K : Smp.Cpus) {L : Smp.State K.n} (h : Smp.Reach K L) (i : Fin K.n) :
    ∀ newer va a pa older, (L.cpu i).hist = newer ++ Event.access va a pa :: older →
      Legal older va a pa :=
  (reach_good (Smp.reach_view h i)).legal

/-- Where the shadow has no leaf for an address, the running CPU translates it with nothing: the
access faults. -/
example (K : Smp.Cpus) {L : Smp.State K.n} (h : Smp.Reach K L) (i : Fin K.n)
    (hrun : (L.cpu i).running = true) {pool : Word → Option Word}
    (hpool : Shadow.PoolView (L.cpu i).shadow pool) {va : Word}
    (hnone : (L.cpu i).shadow.leafOf (untag va) = none) (d : Word) :
    ¬ Hw.Fetch L.cache pool (K.k i).root (K.k i).asid va d := fun hf => by
  rw [l3_no_stale K h i hrun hpool hf] at hnone
  cases hnone

/-! A trace of CPU 0 of a two-CPU lane, each CPU with a shadow pool of four pages (`Shadow::new`
needs more pages than levels); CPU 1 is made and does nothing. The kernel's memory of 32 KiB
holds tables at 0, 0x1000, 0x2000 and 0x3000 that map the user page at 0x40_0000 to the page at
0x4000 with PTE 0x10d7 (page 4 with V, R, W, U, A and D). The kernel switches to those tables,
the CPU fills 0x40_0000 for a read, enters, and EL0 reads the page through a walk from TTBR0's
base. -/

namespace L3Example

def cpu : Cpu := ⟨2, 0, 4, by decide, by decide, by decide, by decide⟩

def cpu1 : Cpu := ⟨2, 1, 4, by decide, by decide, by decide, by decide⟩

/-- The lane: CPU 0 and CPU 1. -/
def lane : Smp.Cpus where
  n := 2
  k i := if i.val = 0 then cpu else cpu1
  cpus_eq i := by
    split <;> rfl
  cpu_eq i := by
    split
    · next h => exact h.symm
    · next h =>
      have := i.isLt
      show 1 = i.val
      omega

def c0 : Fin lane.n := ⟨0, by decide⟩

def c1 : Fin lane.n := ⟨1, by decide⟩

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

theorem own1 : Own cpu st0 st1 := .setPgd rfl (Prod.eta _).symm

theorem own2 : Own cpu st1 st2 :=
  .fill (ms := []) rfl rfl (fun _ => ⟨word, List.mem_singleton_self _, rfl⟩) (Prod.eta _).symm

theorem reach1 : Reach cpu st1 := .step reach0 (.own own1)

theorem reach2 : Reach cpu st2 := .step reach1 (.own own2)

theorem pending2 : st2.pending = .vm := by
  have h1 : st1.pending = .vm := vm_merge (Or.inl rfl)
  exact vm_merge (Or.inl h1)

/-- The entry owes the flush of the VM: TTBR0 walks are off until the stub ran it. -/
theorem stub2 : StubRun cpu st2.shadow (!(Tlb.words st2.owed).vmFlush)
    (Stub.entry (Tlb.words st2.owed) cpu.asid) st2.cache Hw.Cache.empty := by
  rw [show st2.owed = .vm from owed_vm (Or.inl pending2)]
  exact .cons st2.shadow.image (Shadow.PoolView.refl _) rfl
    (.nil st2.shadow.image (Shadow.PoolView.refl _)
      (Hw.Fill.refl : Hw.Fill Hw.Cache.empty _ cpu.root cpu.asid Hw.Cache.empty))

theorem own3 : Own cpu st2 st3 := .enter rfl stub2

theorem reach3 : Reach cpu st3 := .step reach2 (.own own3)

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

theorem own4 : Own cpu st3 st4 := .access _ rfl (Shadow.PoolView.refl _) fetch3 bits.2.2.2.2.2.2

theorem reach4 : Reach cpu st4 := .step reach3 (.own own4)

/-- The walk for 0x40_0000 from TTBR0's base, through the pool after the fill. -/
theorem walks3 : Hw.Walks st3.shadow.image va 0 (cpu.root &&& Hw.ADDR) 3 (desc 3 &&& Hw.ADDR) :=
  .down 0 _ (desc 1) 3 _ reads.1 bits.2.1
    (.down 1 _ (desc 2) 3 _ reads.2.1 bits.2.2.1
      (.down 2 _ (desc 3) 3 _ reads.2.2.1 bits.2.2.2.1 (.here 3 _)))

/-- The leaf entry CPU 0 caches for 0x40_0000 while EL0 runs. -/
def entry : Hw.LeafEntry := ⟨cpu.asid, Hw.page va, 3, leaf⟩

def c5 : Hw.Cache := ⟨[entry], []⟩

theorem fill5 : Hw.Fill st4.cache st4.shadow.image cpu.root cpu.asid c5 :=
  .leaf Hw.Cache.empty va 0 _ 3 _ leaf (Hw.page va) .refl bits.1 .root walks3 reads.2.2.2
    bits.2.2.2.2.1 rfl

/-- CPU 0's TLB caches the leaf. -/
def st5 : State := { st4 with cache := c5 }

theorem own5 : Own cpu st4 st5 := .hwFill _ rfl (Shadow.PoolView.refl _) fill5

/-! The same trace on the lane: CPU 0 takes each step, CPU 1 stays as it was made. -/

def L0 : Smp.State lane.n := Smp.fresh lane len word Hw.Cache.empty (fun _ => old)
def L1 : Smp.State lane.n := L0.set c0 st1
def L2 : Smp.State lane.n := L1.set c0 st2
def L3 : Smp.State lane.n := L2.set c0 st3
def L4 : Smp.State lane.n := L3.set c0 st4

theorem lane0 : Smp.Reach lane L0 :=
  .init len word Hw.Cache.empty (fun _ => old)
    (fun i => by
      show old.size = (if i.val = 0 then cpu else cpu1).pages
      split <;> exact Array.size_replicate ..)
    (fun _ q hq => by rw [(Array.mem_replicate.mp hq).2, Array.size_replicate]; rfl)

theorem lane1 : Smp.Reach lane L1 := .step lane0 (.cpu c0 own1 rfl)

theorem lane2 : Smp.Reach lane L2 :=
  .step lane1 (.cpu c0 (by rw [L1, Smp.view_set_self _ _ rfl]; exact own2) rfl)

theorem lane3 : Smp.Reach lane L3 :=
  .step lane2 (.cpu c0 (by rw [L2, Smp.view_set_self _ _ rfl]; exact own3) rfl)

theorem lane4 : Smp.Reach lane L4 :=
  .step lane3 (.cpu c0 (by rw [L3, Smp.view_set_self _ _ rfl]; exact own4) rfl)

def L5 : Smp.State lane.n := L4.set c0 st5

theorem lane5 : Smp.Reach lane L5 :=
  .step lane4 (.cpu c0 (by rw [L4, Smp.view_set_self _ _ rfl]; exact own5) rfl)

/-- The fill maps the page: a new entry, not executable. -/
example : fillOut.2 = .mapped false := by native_decide

/-- L3.e on the trace: CPU 0's EL0 translates 0x40_0000 with its shadow's leaf for it. -/
example : (L3.cpu c0).shadow.leafOf (untag va) = some leaf :=
  l3_no_stale lane lane3 c0 rfl (Shadow.PoolView.refl _) fetch3

/-- L3.e through the TLB: CPU 0's EL0 translates 0x40_0000 with the cached entry, its shadow's
leaf. -/
example : (L5.cpu c0).shadow.leafOf (untag va) = some leaf := by
  have hu : entry.usable cpu.asid va = true := by native_decide
  have h := l3_no_stale lane lane5 c0 rfl (Shadow.PoolView.refl _)
    (Hw.Fetch.hit entry bits.1 (List.mem_singleton_self _) hu)
  rw [show Hw.asPage entry.level entry.desc entry.vpn = leaf from bits.2.2.2.2.2.1] at h
  exact h

/-- The entry CPU 0 cached is of its own ASID and not global (`Sys.own_new`), so CPU 1 can never
use it, and CPU 1 sees CPU 0's steps as a run of its own (`Smp.reach_view`). -/
example : (entry.asid = cpu.asid ∧ Hw.global entry.desc = false) ∧ cpu1.asid ≠ cpu.asid ∧
    Reach cpu1 (L5.view c1) := by
  refine ⟨?_, by decide, Smp.reach_view lane5 c1⟩
  rcases (own_new (reach_good reach4) own5).1 entry (List.mem_singleton_self _) with h | h
  · cases h
  · exact h

/-- L3.f on the trace: CPU 0 was made with no leaf and owing a flush of the VM; the switch and the
fill keep that flush owed, and at the entry the stub runs it. -/
example : (st0.shadow.leafOf va = none ∧ st0.pending = .vm) ∧ st2.pending = .vm ∧
    ∃ pool, Shadow.PoolView st2.shadow pool ∧
      Hw.Fill Hw.Cache.empty pool cpu.root cpu.asid st3.cache := by
  refine ⟨(l3_remap_reset cpu).1 len word old Hw.Cache.empty [] va, pending2, ?_⟩
  rcases (l3_remap_reset cpu).2 st2 st3 (.own own3) rfl pending2 with ⟨h, -⟩ | ⟨-, h⟩
  · cases h
  · exact h

/-- L3.g on the trace: CPU 0's EL0 read of 0x40_0000 was legal, by the fill before it. -/
example : Legal st3.hist (untag va) .read (leaf &&& Hw.ADDR) :=
  l3_legal_tlb lane lane4 c0 [] _ _ _ _ rfl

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
