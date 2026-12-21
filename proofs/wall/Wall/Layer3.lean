-- SPDX-License-Identifier: MIT
-- Copyright (C) 2026 unkernel contributors

import Wall.Smp

/-!
Layer 3: the shadow and the TLBs over time, for the lane's CPUs in exit mode and in ring mode, with
the switches between them. `Wall/RingSys.lean` models one CPU with its two vCPUs (the host changes
its shadow only while both are stopped or the ring vCPU waits at EL1 after a post or a withdraw, and
walks may read any pool image since the stub's last `dsb ishst`); `Wall/RingGood.lean` proves what
every reachable state of it keeps; `Wall/Smp.lean` puts the lane's CPUs together over one shared
cache, and shows each CPU's view to be a run of the two-vCPU model.

- L3.e No stale access (`l3_no_stale`): while EL0 runs on either vCPU of a CPU, whatever it
  translates a user address with is its shadow's current leaf for it.
- L3.f Remap and reset (`l3_remap_reset`): a CPU made anew (`Runner::new`, after a remap too) has no
  leaf and owes a flush of the VM, which stays owed, with both vCPUs stopped, until an exit entry
  with TTBR0 walks off runs it.
- L3.g The legal TLB statement (`l3_legal_tlb`): every access a CPU's EL0 made, on either vCPU, was
  allowed, to the same page, by kwemu's walk of the kernel's tables as a fill read them, with no
  flush of the address and no switch of address space on that CPU since.

The examples at the end run CPU 0 of a two-CPU lane through a trace with both modes: fills, an exit
entry, ring mode with a hand, a take and an access, a post with a fill while the ring vCPU waits and
a walk over an image in `seen`, an answer, and the ring's leave before a fill that re-levels the
pool. CPU 1 stays in exit mode.
-/

namespace Wall

open Sys (Cpu Event Legal upgradeOp StubRun)

/-- L3.e No stale access. On a lane of any number of CPUs sharing one cache, each in exit mode or in
ring mode, while EL0 runs on either vCPU of CPU `i`, every page descriptor it may translate a user
address `va` with, from a leaf entry the cache holds or from a walk that starts at TTBR0's base or
below a walk entry the cache holds and reads the pool as it is, is the shadow's current leaf for
`va`'s untagged address. So where the shadow has no leaf the access faults, and two entries for one
address cannot disagree. The walk's root is the pool's first page by layer 2 (`l2_ttbr_roots`,
through `Cpu.root_addr`), the same for both vCPUs, so nothing about TTBR0 is assumed.

The other CPUs fill the same cache. A CPU adds only entries of its own ASID and no global leaf, on
either vCPU (`RSys.own_new`): every walk it makes with TTBR0 walks on starts at its root or below a
walk entry that links a page of its pool with its level, also over the pool images its walks may
still read, and an entry that owes a flush of the VM, when walk entries may not, starts with walks
off and turns them on only after that flush. No two CPUs share an ASID (`l2_asids`), so no CPU uses
another's entries (`Smp.reach_view`).

The model has no TTBR1 walk: with T0SZ = T1SZ = 16 and TBI0 = 1 (`l2_registers`) and TBI1 = 0 (the
value `Fence.tcr` writes), the CPU translates an EL0 address through TTBR0 when its bits 55 to 48
are zero (`Hw.inRange`), through TTBR1 only when its bits 63 to 48 are all ones, and gives a
Translation fault for any other address with bits 55 to 48 not zero; TTBR1 gives EL0 no right
(`l2_ttbr1_no_el0`). Walk and leaf entries of TTBR1's tables serve no user address, and the model
lets them come and go at any time (`Smp.Step.others`). -/
theorem l3_no_stale (K : Smp.Cpus) {L : Smp.State K.n} (h : Smp.Reach K L) (i : Fin K.n)
    (hrun : (L.cpu i).exitRun = true ∨ (L.cpu i).ring = .el0) {pool : Word → Option Word}
    (hpool : Shadow.PoolView (L.cpu i).shadow pool) {va d : Word}
    (hf : Hw.Fetch L.cache pool (K.k i).root (K.k i).asid va d) :
    (L.cpu i).shadow.leafOf (untag va) = some d :=
  (RSys.reach_rgood (Smp.reach_view h i)).fetch hrun hpool hf

/-- Where the shadow has no leaf for an address, EL0 on either vCPU translates it with nothing: the
access faults. -/
example (K : Smp.Cpus) {L : Smp.State K.n} (h : Smp.Reach K L) (i : Fin K.n)
    (hrun : (L.cpu i).exitRun = true ∨ (L.cpu i).ring = .el0) {pool : Word → Option Word}
    (hpool : Shadow.PoolView (L.cpu i).shadow pool) {va : Word}
    (hnone : (L.cpu i).shadow.leafOf (untag va) = none) (d : Word) :
    ¬ Hw.Fetch L.cache pool (K.k i).root (K.k i).asid va d := fun hf => by
  rw [l3_no_stale K h i hrun hpool hf] at hnone
  cases hnone

/-- L3.f Remap and reset. A CPU made anew, over any memory and over its pool's old words, with
whatever the TLBs still hold, in exit mode with its ring vCPU parked: its shadow has no leaf, and it
owes a flush of the VM (`Runner::new`'s pending operation). While a CPU of a reachable lane owes a
flush of the VM, its ring vCPU is parked and its exit vCPU stopped, so no vCPU of it walks with
TTBR0 walks on (`ring_quiet_owing_vm`); every step of the lane keeps the flush owed and both vCPUs
stopped, but the CPU's exit entry, which starts with TTBR0 walks off and whose stub runs the flush
first: after it the CPU holds only entries it filled after the flush, from the current pool. A remap
needs every CPU of the lane gone first (`Lane::remap`), so after a remap every CPU is made anew
(`Smp.fresh`). -/
theorem l3_remap_reset (K : Smp.Cpus) :
    (∀ len mem c old i va, ((Smp.fresh K len mem c old).cpu i).shadow.leafOf va = none ∧
      RSys.OwesVm ((Smp.fresh K len mem c old).view i)) ∧
    ∀ {L : Smp.State K.n}, Smp.Reach K L → ∀ i, RSys.OwesVm (L.view i) →
      (L.cpu i).exitRun = false ∧ (L.cpu i).ring = .parked ∧
      ∀ L', Smp.Step K L L' →
        ((L'.cpu i).exitRun = false ∧ (L'.cpu i).ring = .parked ∧ RSys.OwesVm (L'.view i)) ∨
        ((L'.cpu i).exitRun = true ∧ (L'.cpu i).ring = .parked ∧ ∃ pool,
          Shadow.PoolView (L.cpu i).shadow pool ∧
            Hw.Fill Hw.Cache.empty pool (K.k i).root (K.k i).asid L'.cache) := by
  refine ⟨fun len mem c old i va => ⟨Shadow.noLeaf_of_root (fun j => ?_) va, Or.inl rfl⟩,
    fun {L} hL i hv => ?_⟩
  · show (({ Shadow.new (K.k i).pages (K.k i).poolIpa with pool := old i } : Shadow.State).zero
      0).load 0 j = 0
    rw [Shadow.State.load_zero, ite_eq_left rfl]
  have hR := Smp.reach_view hL i
  obtain ⟨hring, hrun, hq⟩ := ring_quiet_owing_vm hR hv
  refine ⟨hrun, hring, fun L' hs => ?_⟩
  cases hs with
  | cpu j hown hlen =>
    rename_i st
    by_cases hj : i = j
    · subst hj
      have hstep : RSys.Step (K.k i) (L.view i) st := .own hown
      rw [Smp.set_cpu_self, Smp.view_set_self L i hlen]
      by_cases hlive : st.exitRun = true ∨ st.ring ≠ .parked
      · obtain ⟨h1, h2, -, hstub⟩ := hq st hstep hlive
        right
        refine ⟨h1, h2, ?_⟩
        cases hstub with
        | cons _ _ _ hrest =>
          cases hrest with
          | nil pool hv' hf => exact ⟨pool, hv', hf⟩
      · left
        have h1 : st.exitRun = false := by
          cases h : st.exitRun
          · rfl
          · exact absurd (Or.inl h) hlive
        have h2 : st.ring = .parked := Classical.byContradiction fun h => hlive (Or.inr h)
        exact ⟨h1, h2, RSys.owing_step (RSys.reach_good hR) hv hstep h1 h2⟩
    · rw [Smp.set_cpu_other L hj, Smp.view_set_other L hj st]
      exact Or.inl ⟨hrun, hring, hv⟩
  | others _ _ => exact Or.inl ⟨hrun, hring, hv⟩

/-- L3.g The legal TLB statement. Every access EL0 made, on either vCPU, at the untagged address
`va`, for `a`, reaching the physical page `pa`: some earlier fill read the kernel's tables, each
table word at some moment during the fill (one 64-bit read per entry), and kwemu's walk of what it
read ends on a PTE that allows `a` and points at `pa`; and nothing on this CPU since that fill
flushed `va`'s page, flushed everything, switched address space or reset the CPU. With layer 1 this
is kwemu's own rule for its software TLB. It holds for every CPU of the lane, in either mode, with
switches (`Smp.reach_view`). -/
theorem l3_legal_tlb (K : Smp.Cpus) {L : Smp.State K.n} (h : Smp.Reach K L) (i : Fin K.n) :
    ∀ newer va a pa older, (L.cpu i).hist = newer ++ Event.access va a pa :: older →
      Legal older va a pa :=
  (RSys.reach_rgood (Smp.reach_view h i)).legal

/-! A trace of CPU 0 of a two-CPU lane, each CPU with a shadow pool of five pages; CPU 1 is made
and stays in exit mode. The kernel's memory of 32 KiB holds tables at 0, 0x1000 and 0x2000, and
leaf tables at 0x3000 and 0x6000 (through 0x5000): 0x40_0000 and 0x60_0000 map the page at 0x4000
(PTE 0x10d7: V, R, W, U, A and D), 0x4000_0000 the page at 0x7000. CPU 0 switches to those tables,
fills 0x40_0000 and 0x60_0000 (five pool pages), switches again (a clear of everything frees them to
their levels) and fills 0x40_0000 again (three of them back). It enters by exit, flushing the VM,
and goes to ring mode: the hand, the take and EL0's read of 0x40_0000. Then a post; while the ring
vCPU waits, the kernel maps 0x40_1000 to the page at 0x7000 and the host fills it, and the CPU
caches the leaf from that pool image before the answer; after the take, EL0 reads 0x40_1000 through
the TLB. Then the ring's leave (a post, the withdraw, the park, the reclaim) and the fill of
0x4000_0000, which needs a table of a level with no free page while another level has one: it
re-levels the pool, and the exit entry flushes the VM with TTBR0 walks off. -/

namespace L3Example

open RSys

def cpu : Cpu := ⟨2, 0, 5, by decide, by decide, by decide, by decide⟩

def cpu1 : Cpu := ⟨2, 1, 5, by decide, by decide, by decide, by decide⟩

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
  if a = 0 then 0x401 else if a = 0x1000 then 0x801 else if a = 0x1008 then 0x1401
  else if a = 0x2010 then 0xc01 else if a = 0x2018 then 0xc01 else if a = 0x3000 then 0x10d7
  else if a = 0x5000 then 0x1801 else if a = 0x6000 then 0x1cd7 else 0

/-- The memory after the kernel maps 0x40_1000 to the page at 0x7000. -/
def word1 (a : Word) : Word := if a = 0x3008 then 0x1cd7 else word a

def va : Word := 0x40_0000

def va2 : Word := 0x40_1000

def va3 : Word := 0x60_0000

def vaR : Word := 0x4000_0000

/-- The shadow leaf for PTE 0x10d7: page 0x4000, EL0 read-write, UXN and PXN, nG, AF. -/
def leaf : Word := 0x0060_0000_0000_4f43

/-- The shadow leaf for PTE 0x1cd7: page 0x7000. -/
def leaf2 : Word := 0x0060_0000_0000_7f43

/-- The table descriptor `table_desc` builds for pool page `c`. -/
def desc (c : Nat) : Word := Fence.poolTableDesc cpu.poolIpa c

abbrev old : Array (Array Word) := Array.replicate 5 (Array.replicate 512 0)

/-- The host's fill of `v` for a read (`Runner::fill`), reading the memory once. -/
def fillAt (st : State) (v : Word) : State :=
  { st with
    shadow := (Shadow.fill (memOf st.len st.mem) st.len 0 v .read st.shadow).1
    pending := Tlb.merge st.pending
      (upgradeOp (Shadow.fill (memOf st.len st.mem) st.len 0 v .read st.shadow).2)
    hist := .fill st.len [st.mem] st.mem 0 :: st.hist
    seen := images st.shadow
      ((Shadow.Op.fill (memOf st.len st.mem) 0 v .read).acts st.len st.shadow) ++ st.seen }

theorem fill_own (st : State) (v : Word) (hf : HostFree st) (hp : st.pgd = some 0)
    (hw : st.ring ≠ .parked → st.shadow.wouldRelevel v = false) : Own cpu st (fillAt st v) :=
  .fill (ms := []) hf hp (fun _ => ⟨st.mem, List.mem_singleton_self _, rfl⟩) (Prod.eta _).symm hw

/-- The kernel's switch to the tables at 0 (`kw_set_pgd`): a clear of everything. -/
def switchAt (st : State) : State :=
  { st with
    shadow := (Shadow.clearAll st.shadow).1
    pending := Tlb.merge st.pending (Shadow.clearAll st.shadow).2
    pgd := some 0
    hist := .switch 0 :: st.hist
    seen := images st.shadow (Shadow.Op.clearAll.acts st.len st.shadow) ++ st.seen }

theorem switch_own (st : State) (hf : HostFree st) : Own cpu st (switchAt st) :=
  .setPgd hf (Prod.eta _).symm

/-- The exit entry, whose stub flushes the VM; the CPU fills nothing yet. -/
def enterAt (st : State) : State :=
  { st.publish with
    orders := .none, cache := Hw.Cache.empty, exitRun := true, seen := [some st.publish.shadow] }

theorem enter_own (st : State) (hm : st.mode = .exit) (hr : st.ring = .parked)
    (he : st.exitRun = false) (hv : st.toPublish = .vm) : Own cpu st (enterAt st) := by
  have hfi : FillsIf cpu (!(Tlb.words st.toPublish).vmFlush) st.seen st.cache st.cache := by
    rw [hv]
    rfl
  have hst : StubRun cpu st.shadow (!(Tlb.words st.toPublish).vmFlush)
      (Stub.entry (Tlb.words st.toPublish) cpu.asid) st.cache Hw.Cache.empty := by
    rw [hv]
    exact .cons st.shadow.image (Shadow.PoolView.refl _) rfl
      (.nil st.shadow.image (Shadow.PoolView.refl _)
        (Hw.Fill.refl : Hw.Fill Hw.Cache.empty _ cpu.root cpu.asid Hw.Cache.empty))
  exact .enter hm hr he hfi hst

/-- The ring vCPU's take and resume, when the published orders ask for nothing. -/
def takeAt (st : State) : State :=
  { st with word := Ring.IDLE, ring := .el0, orders := .none, cache := st.cache }

theorem take_own (st : State) (hr : st.ring = .stub) (hw : st.word = Ring.ANSWERED)
    (ho : Stub.entry (Tlb.words st.orders) cpu.asid = []) : Own cpu st (takeAt st) := by
  have hst : StubRun cpu st.shadow true (Stub.entry (Tlb.words st.orders) cpu.asid) st.cache
      st.cache := by
    rw [ho]
    exact .nil st.shadow.image (Shadow.PoolView.refl _) Hw.Fill.refl
  refine .takeResume hr ?_ hst
  rw [hw]
  rfl

def st0 : State := State.fresh cpu len word old Hw.Cache.empty []
def st1 : State := switchAt st0
def st2 : State := fillAt st1 va
def st3 : State := fillAt st2 va3
def st4 : State := switchAt st3
def st5 : State := fillAt st4 va
def st6 : State := enterAt st5
def st7 : State := { st6 with exitRun := false }
def st8 : State := { st7 with mode := .ring }
/-- The hand: `prepare_entry` publishes nothing to run, and the ring vCPU runs in the stub. -/
def st9 : State :=
  { st8.publish with word := Ring.ANSWERED, ring := .stub, seen := [some st8.publish.shadow] }
def st10 : State := takeAt st9
/-- EL0 reads 0x40_0000 on the ring vCPU. -/
def st11 : State := { st10 with hist := .access (untag va) .read (leaf &&& Hw.ADDR) :: st10.hist }
def st12 : State := { st11 with word := Ring.POSTED, ring := .stub }
def st13 : State := { st12 with mem := word1 }
/-- The fill of 0x40_1000 while the ring vCPU waits in the stub: one store, the leaf. -/
def st14 : State := fillAt st13 va2

/-- The pool image after that store, in `seen`. -/
def img : Shadow.State := st13.shadow.store 4 1 leaf2

/-- The leaf entry the CPU caches for 0x40_1000 from that image. -/
def entry2 : Hw.LeafEntry := ⟨cpu.asid, Hw.page va2, 3, leaf2⟩

def c15 : Hw.Cache := ⟨[entry2], []⟩

def st15 : State :=
  { st14 with cache := c15, seen := [] ++ some img :: st13.seen.takeWhile (·.isSome) }
/-- The answer: `prepare_entry` publishes nothing to run, and the DSB cuts `seen` to the image. -/
def st16 : State := { st15.publish with word := Ring.ANSWERED, seen := [some st15.publish.shadow] }
def st17 : State := takeAt st16
/-- EL0 reads 0x40_1000 on the ring vCPU, through the cached entry. -/
def st18 : State :=
  { st17 with hist := .access (untag va2) .read (leaf2 &&& Hw.ADDR) :: st17.hist }
def st19 : State := { st18 with word := Ring.POSTED, ring := .stub }
def st20 : State := { st19 with word := Ring.WITHDRAWN }
def st21 : State := { st20 with ring := .parked }
def st22 : State := { st21 with mode := .exit, word := Ring.IDLE }
/-- The fill of 0x4000_0000, with the ring vCPU parked: it re-levels the pool. -/
def st23 : State := fillAt st22 vaR
def st24 : State := enterAt st23

/-- The bits of the walks for 0x40_0000 and 0x40_1000: evaluated by compiled code. -/
theorem bits : Hw.inRange va = true ∧ Hw.inRange va2 = true ∧ Hw.isTable 0 (desc 1) = true ∧
    Hw.isTable 1 (desc 2) = true ∧ Hw.isTable 2 (desc 4) = true ∧ Hw.isLeaf 3 leaf = true ∧
    Hw.isLeaf 3 leaf2 = true ∧ Hw.asPage 3 leaf (Hw.page va) = leaf ∧
    Hw.asPage entry2.level entry2.desc entry2.vpn = leaf2 ∧ entry2.usable cpu.asid va2 = true ∧
    (Arm.el0Page leaf).allows .read = true ∧ (Arm.el0Page leaf2).allows .read = true := by
  native_decide

/-- What the pool holds after the refill of 0x40_0000, read where the walk for it reads it, and
what the image after the fill of 0x40_1000 holds where the walk for that reads it: evaluated by
compiled code. -/
theorem reads :
    Hw.read st10.shadow.image va 0 (cpu.root &&& Hw.ADDR) = some (desc 1) ∧
    Hw.read st10.shadow.image va 1 (desc 1 &&& Hw.ADDR) = some (desc 2) ∧
    Hw.read st10.shadow.image va 2 (desc 2 &&& Hw.ADDR) = some (desc 4) ∧
    Hw.read st10.shadow.image va 3 (desc 4 &&& Hw.ADDR) = some leaf ∧
    Hw.read img.image va2 0 (cpu.root &&& Hw.ADDR) = some (desc 1) ∧
    Hw.read img.image va2 1 (desc 1 &&& Hw.ADDR) = some (desc 2) ∧
    Hw.read img.image va2 2 (desc 2 &&& Hw.ADDR) = some (desc 4) ∧
    Hw.read img.image va2 3 (desc 4 &&& Hw.ADDR) = some leaf2 := by
  native_decide

/-- The values the steps' conditions read: evaluated by compiled code. -/
theorem vals : st5.pending = .vm ∧ (Tlb.words st8.toPublish).vmFlush = false ∧
    Stub.entry (Tlb.words st9.orders) cpu.asid = [] ∧
    st13.shadow.wouldRelevel va2 = false ∧
    (Shadow.Op.fill (memOf st13.len st13.mem) 0 va2 .read).acts st13.len st13.shadow =
      [.store ⟨4, 1, leaf2⟩] ∧
    (Tlb.words st15.toPublish).vmFlush = false ∧
    Stub.entry (Tlb.words st16.orders) cpu.asid = [] ∧
    st22.shadow.wouldRelevel vaR = true ∧ st23.shadow.relevelled = true := by
  native_decide

theorem own1 : Own cpu st0 st1 := switch_own st0 ⟨rfl, Or.inl rfl⟩
theorem own2 : Own cpu st1 st2 := fill_own st1 va ⟨rfl, Or.inl rfl⟩ rfl fun h => absurd rfl h
theorem own3 : Own cpu st2 st3 := fill_own st2 va3 ⟨rfl, Or.inl rfl⟩ rfl fun h => absurd rfl h
theorem own4 : Own cpu st3 st4 := switch_own st3 ⟨rfl, Or.inl rfl⟩
theorem own5 : Own cpu st4 st5 := fill_own st4 va ⟨rfl, Or.inl rfl⟩ rfl fun h => absurd rfl h
theorem own6 : Own cpu st5 st6 := enter_own st5 rfl rfl rfl (toPublish_vm (Or.inl vals.1))
theorem own7 : Own cpu st6 st7 := .exit rfl
theorem own8 : Own cpu st7 st8 := .startRing rfl rfl rfl rfl
theorem own9 : Own cpu st8 st9 := .hand rfl rfl rfl rfl vals.2.1
theorem own10 : Own cpu st9 st10 := take_own st9 rfl rfl vals.2.2.1

/-- EL0's translation of 0x40_0000 on the ring vCPU: a walk from TTBR0's base through the pool. -/
theorem fetch10 : Hw.Fetch st10.cache st10.shadow.image cpu.root cpu.asid va leaf :=
  Hw.Fetch.walk_eq 0 (cpu.root &&& Hw.ADDR) 3 (desc 4 &&& Hw.ADDR) leaf bits.1 .root
    (.down 0 _ (desc 1) 3 _ reads.1 bits.2.2.1
      (.down 1 _ (desc 2) 3 _ reads.2.1 bits.2.2.2.1
        (.down 2 _ (desc 4) 3 _ reads.2.2.1 bits.2.2.2.2.1 (.here 3 _))))
    reads.2.2.2.1 bits.2.2.2.2.2.1 bits.2.2.2.2.2.2.2.1

theorem own11 : Own cpu st10 st11 :=
  .access _ (Or.inr rfl) (Shadow.PoolView.refl _) fetch10 bits.2.2.2.2.2.2.2.2.2.2.1
theorem own12 : Own cpu st11 st12 := .post rfl rfl
theorem own13 : Own cpu st12 st13 := .kernelWrite word1
theorem own14 : Own cpu st13 st14 :=
  fill_own st13 va2 ⟨rfl, Or.inr (Or.inl rfl)⟩ rfl fun _ => vals.2.2.2.1

/-- The fill's one store makes `img`, the newest image of `seen`. -/
theorem seen14 : st14.seen = [] ++ some img :: st13.seen := by
  show images st13.shadow
    ((Shadow.Op.fill (memOf st13.len st13.mem) 0 va2 .read).acts st13.len st13.shadow) ++
      st13.seen = _
  rw [vals.2.2.2.2.1]
  rfl

/-- The CPU caches the leaf for 0x40_1000 by a walk over that image, from TTBR0's base. -/
theorem fill15 : Hw.Fill st14.cache img.image cpu.root cpu.asid c15 :=
  .leaf Hw.Cache.empty va2 0 _ 3 _ leaf2 (Hw.page va2) .refl bits.2.1 .root
    (.down 0 _ (desc 1) 3 _ reads.2.2.2.2.1 bits.2.2.1
      (.down 1 _ (desc 2) 3 _ reads.2.2.2.2.2.1 bits.2.2.2.1
        (.down 2 _ (desc 4) 3 _ reads.2.2.2.2.2.2.1 bits.2.2.2.2.1 (.here 3 _))))
    reads.2.2.2.2.2.2.2 bits.2.2.2.2.2.2.1 rfl

theorem own15 : Own cpu st14 st15 := by
  refine .hwFill (Or.inr fun h => by cases h) ?_
  rw [seen14]
  exact .mk (Shadow.PoolView.refl img) fill15

theorem own16 : Own cpu st15 st16 := .answer rfl rfl rfl vals.2.2.2.2.2.1
theorem own17 : Own cpu st16 st17 := take_own st16 rfl rfl vals.2.2.2.2.2.2.1

/-- EL0's translation of 0x40_1000 on the ring vCPU: the entry cached from the image. -/
theorem fetch17 : Hw.Fetch st17.cache st17.shadow.image cpu.root cpu.asid va2 leaf2 := by
  have h : Hw.Fetch st17.cache st17.shadow.image cpu.root cpu.asid va2
      (Hw.asPage entry2.level entry2.desc entry2.vpn) :=
    .hit entry2 bits.2.1 (List.mem_singleton_self _) bits.2.2.2.2.2.2.2.2.2.1
  rwa [bits.2.2.2.2.2.2.2.2.1] at h

theorem own18 : Own cpu st17 st18 :=
  .access _ (Or.inr rfl) (Shadow.PoolView.refl _) fetch17 bits.2.2.2.2.2.2.2.2.2.2.2
theorem own19 : Own cpu st18 st19 := .post rfl rfl
theorem own20 : Own cpu st19 st20 := .withdraw .kernel rfl
theorem own21 : Own cpu st20 st21 := .park rfl rfl
theorem own22 : Own cpu st21 st22 := .reclaimStop rfl rfl rfl (Or.inl rfl)
theorem own23 : Own cpu st22 st23 :=
  fill_own st22 vaR ⟨rfl, Or.inl rfl⟩ rfl fun h => absurd rfl h
theorem own24 : Own cpu st23 st24 :=
  enter_own st23 rfl rfl rfl (toPublish_vm (Or.inr (Or.inl vals.2.2.2.2.2.2.2.2)))

/-! The same trace on the lane: CPU 0 takes each step, CPU 1 stays as it was made. -/

theorem step_of {L : Smp.State lane.n} {st st' : State} (hv : L.view c0 = st)
    (ho : Own cpu st st') (hlen : st'.len = L.len) : Smp.Step lane L (L.set c0 st') :=
  .cpu c0 (by rw [hv]; exact ho) hlen

def L0 : Smp.State lane.n := Smp.fresh lane len word Hw.Cache.empty (fun _ => old)
def L1 : Smp.State lane.n := L0.set c0 st1
def L2 : Smp.State lane.n := L1.set c0 st2
def L3 : Smp.State lane.n := L2.set c0 st3
def L4 : Smp.State lane.n := L3.set c0 st4
def L5 : Smp.State lane.n := L4.set c0 st5
def L6 : Smp.State lane.n := L5.set c0 st6
def L7 : Smp.State lane.n := L6.set c0 st7
def L8 : Smp.State lane.n := L7.set c0 st8
def L9 : Smp.State lane.n := L8.set c0 st9
def L10 : Smp.State lane.n := L9.set c0 st10
def L11 : Smp.State lane.n := L10.set c0 st11
def L12 : Smp.State lane.n := L11.set c0 st12
def L13 : Smp.State lane.n := L12.set c0 st13
def L14 : Smp.State lane.n := L13.set c0 st14
def L15 : Smp.State lane.n := L14.set c0 st15
def L16 : Smp.State lane.n := L15.set c0 st16
def L17 : Smp.State lane.n := L16.set c0 st17
def L18 : Smp.State lane.n := L17.set c0 st18
def L19 : Smp.State lane.n := L18.set c0 st19
def L20 : Smp.State lane.n := L19.set c0 st20
def L21 : Smp.State lane.n := L20.set c0 st21
def L22 : Smp.State lane.n := L21.set c0 st22
def L23 : Smp.State lane.n := L22.set c0 st23
def L24 : Smp.State lane.n := L23.set c0 st24

theorem lane0 : Smp.Reach lane L0 :=
  .init len word Hw.Cache.empty (fun _ => old)
    (fun i => by
      show old.size = (if i.val = 0 then cpu else cpu1).pages
      split <;> exact Array.size_replicate ..)
    (fun _ q hq => by rw [(Array.mem_replicate.mp hq).2, Array.size_replicate]; rfl)

theorem lane1 : Smp.Reach lane L1 := .step lane0 (step_of rfl own1 rfl)
theorem lane2 : Smp.Reach lane L2 := .step lane1 (step_of (Smp.view_set_self _ _ rfl) own2 rfl)
theorem lane3 : Smp.Reach lane L3 := .step lane2 (step_of (Smp.view_set_self _ _ rfl) own3 rfl)
theorem lane4 : Smp.Reach lane L4 := .step lane3 (step_of (Smp.view_set_self _ _ rfl) own4 rfl)
theorem lane5 : Smp.Reach lane L5 := .step lane4 (step_of (Smp.view_set_self _ _ rfl) own5 rfl)
theorem lane6 : Smp.Reach lane L6 := .step lane5 (step_of (Smp.view_set_self _ _ rfl) own6 rfl)
theorem lane7 : Smp.Reach lane L7 := .step lane6 (step_of (Smp.view_set_self _ _ rfl) own7 rfl)
theorem lane8 : Smp.Reach lane L8 := .step lane7 (step_of (Smp.view_set_self _ _ rfl) own8 rfl)
theorem lane9 : Smp.Reach lane L9 := .step lane8 (step_of (Smp.view_set_self _ _ rfl) own9 rfl)
theorem lane10 : Smp.Reach lane L10 :=
  .step lane9 (step_of (Smp.view_set_self _ _ rfl) own10 rfl)
theorem lane11 : Smp.Reach lane L11 :=
  .step lane10 (step_of (Smp.view_set_self _ _ rfl) own11 rfl)
theorem lane12 : Smp.Reach lane L12 :=
  .step lane11 (step_of (Smp.view_set_self _ _ rfl) own12 rfl)
theorem lane13 : Smp.Reach lane L13 :=
  .step lane12 (step_of (Smp.view_set_self _ _ rfl) own13 rfl)
theorem lane14 : Smp.Reach lane L14 :=
  .step lane13 (step_of (Smp.view_set_self _ _ rfl) own14 rfl)
theorem lane15 : Smp.Reach lane L15 :=
  .step lane14 (step_of (Smp.view_set_self _ _ rfl) own15 rfl)
theorem lane16 : Smp.Reach lane L16 :=
  .step lane15 (step_of (Smp.view_set_self _ _ rfl) own16 rfl)
theorem lane17 : Smp.Reach lane L17 :=
  .step lane16 (step_of (Smp.view_set_self _ _ rfl) own17 rfl)
theorem lane18 : Smp.Reach lane L18 :=
  .step lane17 (step_of (Smp.view_set_self _ _ rfl) own18 rfl)
theorem lane19 : Smp.Reach lane L19 :=
  .step lane18 (step_of (Smp.view_set_self _ _ rfl) own19 rfl)
theorem lane20 : Smp.Reach lane L20 :=
  .step lane19 (step_of (Smp.view_set_self _ _ rfl) own20 rfl)
theorem lane21 : Smp.Reach lane L21 :=
  .step lane20 (step_of (Smp.view_set_self _ _ rfl) own21 rfl)
theorem lane22 : Smp.Reach lane L22 :=
  .step lane21 (step_of (Smp.view_set_self _ _ rfl) own22 rfl)
theorem lane23 : Smp.Reach lane L23 :=
  .step lane22 (step_of (Smp.view_set_self _ _ rfl) own23 rfl)

set_option maxRecDepth 4096 in
/-- The lane's step to the exit entry after the re-level (checking that it keeps the memory's
length unfolds the whole trace, hence the larger depth). -/
theorem step24 : Smp.Step lane L23 L24 := step_of (Smp.view_set_self _ _ rfl) own24 rfl

/-- CPU 0's own model reaches each state of the trace. -/
theorem reach_c0 {L : Smp.State lane.n} {st : State} (h : Smp.Reach lane L) (hv : L.view c0 = st) :
    Reach cpu st := by
  have h' := Smp.reach_view h c0
  rw [hv] at h'
  exact h'

/-! The theorems on the trace. -/

/-- L3.e in ring mode: after the hand and the take, CPU 0's EL0 runs on the ring vCPU and
translates 0x40_0000 with its shadow's leaf for it. -/
example : (L10.cpu c0).shadow.leafOf (untag va) = some leaf :=
  l3_no_stale lane lane10 c0 (Or.inr rfl) (Shadow.PoolView.refl _) fetch10

/-- L3.g in ring mode: that read was legal, by the fill before it. -/
example : Legal st10.hist (untag va) .read (leaf &&& Hw.ADDR) :=
  l3_legal_tlb lane lane11 c0 [] _ _ _ _ rfl

/-- The walk the CPU made over an image in `seen` while the ring vCPU waited, before the answer:
the image is in `seen`, and the entry it cached is of CPU 0's ASID and not global
(`RSys.own_new`), so CPU 1, whose ASID differs, never uses it, and CPU 1 sees CPU 0's steps as a
run of its own, in exit mode (`Smp.reach_view`). -/
example : some img ∈ st14.seen ∧ (entry2.asid = cpu.asid ∧ Hw.global entry2.desc = false) ∧
    cpu1.asid ≠ cpu.asid ∧ Reach cpu1 (L23.view c1) ∧ (L23.cpu c1).mode = .exit := by
  refine ⟨by rw [seen14]; exact List.mem_cons_self .., ?_, by decide, Smp.reach_view lane23 c1,
    rfl⟩
  have hg := reach_rgood (reach_c0 lane14 (Smp.view_set_self _ _ rfl))
  rcases (own_new hg own15).1 entry2 (List.mem_singleton_self _) with h | h
  · cases h
  · exact h

/-- L3.e through the TLB: after the answer and the take, CPU 0's EL0 translates 0x40_1000 with the
entry cached from the image, its shadow's leaf. -/
example : (L17.cpu c0).shadow.leafOf (untag va2) = some leaf2 :=
  l3_no_stale lane lane17 c0 (Or.inr rfl) (Shadow.PoolView.refl _) fetch17

/-- L3.g on that read. -/
example : Legal st17.hist (untag va2) .read (leaf2 &&& Hw.ADDR) :=
  l3_legal_tlb lane lane18 c0 [] _ _ _ _ rfl

/-- The fill of 0x4000_0000 after the ring's leave re-levels the pool: the shadow before it holds
the invariant, and `would_relevel_exact` makes the code's `would_relevel` (true here) its choice to
re-level. -/
example : Shadow.Inv len st22.shadow ∧ st22.shadow.wouldRelevel vaR = true ∧
    st22.shadow.relevels vaR = true := by
  have hinv : Shadow.Inv len st22.shadow :=
    (reach_good (reach_c0 lane22 (Smp.view_set_self _ _ rfl))).inv
  exact ⟨hinv, vals.2.2.2.2.2.2.2.1,
    ((would_relevel_exact hinv.1.shape vaR).1).symm.trans vals.2.2.2.2.2.2.2.1⟩

/-- `ring_quiet_owing_vm` after the re-level: CPU 0 owes a flush of the VM, its ring vCPU is parked
and its exit vCPU stopped, and the exit entry that follows flushes the VM with TTBR0 walks off. -/
example : st23.ring = .parked ∧ st23.exitRun = false ∧ st24.exitRun = true ∧
    StubRun cpu st23.shadow false [.vmalle1is] st23.cache st24.cache := by
  obtain ⟨h1, h2, h3⟩ := ring_quiet_owing_vm (reach_c0 lane23 (Smp.view_set_self _ _ rfl))
    (Or.inr (Or.inl vals.2.2.2.2.2.2.2.2))
  obtain ⟨h4, -, -, h5⟩ := h3 st24 (.own own24) (Or.inl rfl)
  exact ⟨h1, h2, h4, h5⟩

/-- L3.f on the trace: CPU 0 was made with no leaf and owing a flush of the VM; after the re-level
it owes one again, and the lane's step that lets its EL0 run is the exit entry, whose stub flushes
the VM before any fill. -/
example : ((L0.cpu c0).shadow.leafOf va = none ∧ OwesVm (L0.view c0)) ∧
    ∃ pool, Shadow.PoolView (L23.cpu c0).shadow pool ∧
      Hw.Fill Hw.Cache.empty pool cpu.root cpu.asid st24.cache := by
  refine ⟨(l3_remap_reset lane).1 len word Hw.Cache.empty (fun _ => old) c0 va, ?_⟩
  have hv : OwesVm (L23.view c0) := by
    rw [show L23.view c0 = st23 from Smp.view_set_self _ _ rfl]
    exact Or.inr (Or.inl vals.2.2.2.2.2.2.2.2)
  obtain ⟨-, -, h⟩ := (l3_remap_reset lane).2 lane23 c0 hv
  rcases h L24 step24 with ⟨h1, -⟩ | ⟨-, -, h2⟩
  · cases h1
  · exact h2

example : leaf &&& Hw.ADDR = 0x4000 ∧ leaf2 &&& Hw.ADDR = 0x7000 := by decide

end L3Example

end Wall
