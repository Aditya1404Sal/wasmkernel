-- SPDX-License-Identifier: MIT
-- Copyright (C) 2026 unkernel contributors

import Wall.Smp

/-!
Layer 3: the shadow and the TLBs over time, for the lane's CPUs in exit mode and in ring mode, with
the switches between them. `Wall/RingSys.lean` models one CPU with its two vCPUs (the host changes
its shadow only while both are stopped or the ring vCPU waits at EL1 after a post or a withdraw, and
walks may come at any time, a flush of the VM owed or not, and read any pool image since the last
`dsb ishst` before EL0 ran: the stub's in exit mode, the kernel thread's before its last answer or
hand in ring mode); `Wall/RingGood.lean` proves what every reachable state of it keeps;
`Wall/Smp.lean` puts the lane's CPUs together over one shared cache, and shows each CPU's view to be
a run of the two-vCPU model.

- L3.e No stale access (`l3_no_stale`): while EL0 runs on either vCPU of a CPU, whatever it
  translates a user address with is its shadow's current leaf for it.
- L3.f Remap and reset (`l3_remap_reset`): a CPU made anew (`Runner::new`, after a remap too) has no
  leaf and owes a flush of the VM, which stays owed, with both vCPUs stopped and nothing but zeros
  written into its pool, until an exit entry runs it.
- L3.f, the walks meanwhile (`l3_owing_walks`): a CPU may walk while it owes a flush of the VM, and
  what those walks cache is of its own ASID and not global.
- L3.g The legal TLB statement (`l3_legal_tlb`): every access a CPU's EL0 made, on either vCPU, was
  allowed, to the same page, by kwemu's walk of the kernel's tables as a fill read them, with no
  flush of the address and no switch of address space on that CPU since.

The examples at the end run CPU 0 of a two-CPU lane through a trace with both modes: fills, an exit
entry, ring mode with a hand, a take and an access, a post with a fill while the ring vCPU waits and
a walk over an image in `seen`, an answer, and the ring's leave before a fill that re-levels the
pool, a walk while the flush of the VM is owed, the entry that runs it and the fill that then maps.
Three branches of it follow: a walk over the pool in the middle of a fill that links a new table
page; a walk after a re-level that starts below a walk entry cached before it; and CPU 1 running in
exit mode while CPU 0's EL0 runs on its ring vCPU.
-/

namespace Wall

open Sys (Cpu Event Legal upgradeOp StubRun)

/-- L3.e No stale access. On a lane of 1 to 64 CPUs (`Cpu.cpus_le`) sharing one cache, each in exit
mode or in ring mode, while EL0 runs on either vCPU of CPU `i`, every page descriptor it may
translate a user address `va` with, from a leaf entry the cache holds or from a walk that starts at
TTBR0's base or below a walk entry the cache holds and reads the pool as it is, is the shadow's
current leaf for `va`'s untagged address. So where the shadow has no leaf the access faults, and two
entries for one address cannot disagree. The walk's root is the pool's first page by layer 2
(`l2_ttbr_roots`, through `Cpu.root_addr`), the same for both vCPUs, so nothing about TTBR0 is
assumed.

The other CPUs fill the same cache. A CPU adds only entries of its own ASID and no global leaf, on
either vCPU (`RSys.own_new`): every walk it makes, at any time, starts at its root or below a walk
entry that links a page of its pool with its level, also over the pool images its walks may still
read. While it owes a flush of the VM, that level is the page's when the flush became owed, and the
host writes only zeros into the pool (`RSys.Based`, `l3_owing_walks`). Before the first flush of a
lane just opened the TLBs may hold anything, and that flush empties them before EL0 first runs
(`Smp.Ok`). No two CPUs share an ASID (`l2_asids`), so no CPU uses another's entries
(`Smp.reach_view`).

The model has no TTBR1 walk: with T0SZ = T1SZ = 16, TBI0 = 1 and TBI1 = 0 (`l2_registers`), the CPU
translates an EL0 address through TTBR0 when its bits 55 to 48 are zero (`Hw.inRange`), through
TTBR1 only when its bits 63 to 48 are all ones, and gives a Translation fault for any other address
with bits 55 to 48 not zero; TTBR1 gives EL0 no right (`l2_ttbr1_no_el0`). Walk and leaf entries of
TTBR1's tables serve no user address, and the model lets them come and go at any time
(`Smp.Step.others`). -/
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

/-- L3.f Remap and reset. A CPU made anew (`RSys.State.fresh`, what `Own.reset` gives one CPU of a
running lane, `Smp.State.remap` every CPU after a remap, and `Smp.fresh` every CPU of a lane just
opened), over any memory and over its pool's old words, with whatever the TLBs still hold, whatever
images of the pool its walks may still read, and whatever happened on it before, in exit mode with
its ring vCPU parked: its shadow has no leaf, and it owes a flush of the VM (`Runner::new`'s pending
operation). While a CPU of a reachable lane owes a flush of the VM, its ring vCPU is parked and its
exit vCPU stopped; every step of the lane, a remap included, keeps the flush owed and both vCPUs
stopped, and writes nothing but zeros into the CPU's pool, but the CPU's exit entry, whose stub runs
the flush before EL0: after it the CPU holds only entries it filled after the flush, from the
current pool. The CPU may walk all that time (`l3_owing_walks`). -/
theorem l3_remap_reset (K : Smp.Cpus) :
    (∀ i len mem old c hist seen va,
      (RSys.State.fresh (K.k i) len mem old c hist seen).shadow.leafOf va = none ∧
        RSys.OwesVm (RSys.State.fresh (K.k i) len mem old c hist seen)) ∧
    ∀ {L : Smp.State K.n}, Smp.Reach K L → ∀ i, RSys.OwesVm (L.view i) →
      (L.cpu i).exitRun = false ∧ (L.cpu i).ring = .parked ∧
      ∀ L', Smp.Step K L L' →
        ((L'.cpu i).exitRun = false ∧ (L'.cpu i).ring = .parked ∧ RSys.OwesVm (L'.view i) ∧
          Shadow.Zeroed (L'.cpu i).shadow (L.cpu i).shadow) ∨
        ((L'.cpu i).exitRun = true ∧ (L'.cpu i).ring = .parked ∧ ∃ pool,
          Shadow.PoolView (L.cpu i).shadow pool ∧
            Hw.Fill Hw.Cache.empty pool (K.k i).root (K.k i).asid L'.cache) := by
  refine ⟨fun i len mem old c hist seen va => ⟨Shadow.noLeaf_of_root (fun j => ?_) va,
    Or.inl rfl⟩, fun {L} hL i hv => ?_⟩
  · show ((RSys.oldPool (K.k i) old).zero 0).load 0 j = 0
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
      obtain ⟨hz, hq'⟩ := hq st hstep
      by_cases hlive : st.exitRun = true ∨ st.ring ≠ .parked
      · obtain ⟨h1, h2, -, hfill⟩ := hq' hlive
        exact Or.inr ⟨h1, h2, hfill⟩
      · left
        have h1 : st.exitRun = false := by
          cases h : st.exitRun
          · rfl
          · exact absurd (Or.inl h) hlive
        have h2 : st.ring = .parked := Classical.byContradiction fun h => hlive (Or.inr h)
        exact ⟨h1, h2, RSys.owing_step (RSys.reach_good hR) hv hstep h1 h2, hz⟩
    · rw [Smp.set_cpu_other L hj, Smp.view_set_other L hj st]
      exact Or.inl ⟨hrun, hring, hv, Shadow.Zeroed.refl _⟩
  | others _ _ => exact Or.inl ⟨hrun, hring, hv, Shadow.Zeroed.refl _⟩
  | remap len mem hstop =>
    exact Or.inl ⟨rfl, rfl, Or.inl rfl,
      (hq _ (.own (.reset len mem (hstop i).1 (hstop i).2))).1⟩

/-- L3.f, the walks meanwhile. On a lane one of whose CPUs has flushed the VM since the lane was
opened (`Smp.Flushed`; no EL0 of the lane runs before that), a CPU that owes a flush of the VM may
walk through TTBR0 at any time, from its root and below any walk entry it holds, and its walks are
harmless: there is one shadow state `s0`, with the shadow's invariant (the shadow when the flush
became owed, `RSys.Base`), such that every word of the CPU's pool is `s0`'s word or 0, and every
walk entry a walk of the CPU could start below links a pool page with the level the walk expects
there in `s0`. And every step of a CPU, whether it owes a flush or not, adds to the TLBs and walk
caches only entries of its own ASID and no global leaf entry; the flush then removes them. -/
theorem l3_owing_walks (K : Smp.Cpus) {L : Smp.State K.n} (h : Smp.Flushed K L) (i : Fin K.n) :
    (RSys.OwesVm (L.view i) → ∃ len0 s0, Shadow.Inv len0 s0 ∧
      Shadow.Zeroed (L.cpu i).shadow s0 ∧
      ∀ w ∈ L.cache.walks, Sys.SeenWalk (K.k i) w → Sys.Placed s0 w) ∧
    ∀ st, RSys.Own (K.k i) (L.view i) st →
      (∀ e ∈ st.cache.leaves, e ∈ L.cache.leaves ∨
        (e.asid = (K.k i).asid ∧ Hw.global e.desc = false)) ∧
      (∀ w ∈ st.cache.walks, w ∈ L.cache.walks ∨ w.asid = (K.k i).asid) := by
  have hb := h.based i
  refine ⟨fun hv => ?_, fun st hs =>
    RSys.own_new (RSys.reach_rgood (Smp.reach_view h.reach i)) hb hs⟩
  obtain ⟨len0, s0, h0⟩ := hb hv
  exact ⟨len0, s0, h0.inv, h0.words, h0.placed⟩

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

/-! A trace of CPU 0 of a two-CPU lane, each CPU with a shadow pool of five pages; CPU 1 is made and
takes no step (it does in the last branch below). The kernel's memory of 32 KiB holds tables at 0,
0x1000 and 0x2000, and leaf tables at 0x3000 and 0x6000 (through 0x5000): 0x40_0000 and 0x60_0000
map the page at 0x4000 (PTE 0x10d7: V, R, W, U, A and D), 0x4000_0000 the page at 0x7000. CPU 0
switches to those tables and enters by exit, which flushes the VM (it fills nothing before that). It
fills 0x40_0000 and 0x60_0000 (five pool pages), switches again (a clear of everything frees them to
their levels) and fills 0x40_0000 again (three of them back). It enters by exit, flushing its ASID,
and goes to ring mode: the hand, the take and EL0's read of 0x40_0000.
Then a post; while the ring vCPU waits, the kernel maps 0x40_1000 to the page at 0x7000 and the host
fills it, and the CPU caches the leaf from that pool image before the answer; after the take, EL0
reads 0x40_1000 through the TLB. Then the ring's leave (a post, the withdraw, the park, the reclaim)
and the fill of 0x4000_0000, which needs a table of a level with no free page while another level
has one: it re-levels the pool and maps nothing. While the flush of the VM is owed the CPU walks the
pool as it was before the re-level and caches a leaf for 0x40_0000, which the shadow has no more;
the exit entry flushes the VM, the next fill of 0x4000_0000 maps it, and EL0 reads it. -/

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

theorem fill_own {k : Cpu} (st : State) (v : Word) (hf : HostFree st) (hn : ¬ OwesVm st)
    (hp : st.pgd = some 0) (hw : st.ring ≠ .parked → st.shadow.wouldRelevel v = false) :
    Own k st (fillAt st v) :=
  .fill (ms := []) hf hn hp (fun _ => ⟨st.mem, List.mem_singleton_self _, rfl⟩) (Prod.eta _).symm hw

/-- The kernel's switch to the tables at 0 (`kw_set_pgd`): a clear of everything. -/
def switchAt (st : State) : State :=
  { st with
    shadow := (Shadow.clearAll st.shadow).1
    pending := Tlb.merge st.pending (Shadow.clearAll st.shadow).2
    pgd := some 0
    hist := .switch 0 :: st.hist
    seen := images st.shadow (Shadow.Op.clearAll.acts st.len st.shadow) ++ st.seen }

theorem switch_own {k : Cpu} (st : State) (hf : HostFree st) : Own k st (switchAt st) :=
  .setPgd hf (Prod.eta _).symm

/-- The exit entry, after which the CPU holds nothing: its stub flushes the VM, or it held nothing
before. The CPU fills nothing yet. -/
def enterAt (st : State) : State :=
  { st.publish with
    orders := .none, cache := Hw.Cache.empty, exitRun := true, seen := [some st.publish.shadow] }

/-- Orders run over an empty cache leave it empty. -/
theorem stub_empty (k : Cpu) (s : Shadow.State) :
    ∀ ops, StubRun k s ops Hw.Cache.empty Hw.Cache.empty
  | [] => .nil s.image (Shadow.PoolView.refl _) .refl
  | op :: ops => .cons s.image (Shadow.PoolView.refl _) .refl (by
      have h : Hw.apply op Hw.Cache.empty = Hw.Cache.empty := by cases op <;> rfl
      rw [h]
      exact stub_empty k s ops)

theorem enter_own {k : Cpu} (st : State) (hm : st.mode = .exit) (hr : st.ring = .parked)
    (he : st.exitRun = false) (hc : st.toPublish = .vm ∨ st.cache = Hw.Cache.empty) :
    Own k st (enterAt st) := by
  refine .enter hm hr he .done ?_
  rcases hc with h | h
  · rw [h]
    exact .cons st.shadow.image (Shadow.PoolView.refl _) .refl (stub_empty k st.shadow [])
  · rw [h]
    exact stub_empty k st.shadow _

/-- The ring vCPU's take and resume, when the published orders ask for nothing. -/
def takeAt (st : State) : State :=
  { st with word := Ring.IDLE, ring := .el0, orders := .none, cache := st.cache }

theorem take_own (st : State) (hr : st.ring = .stub) (hw : st.word = Ring.ANSWERED)
    (ho : Stub.entry (Tlb.words st.orders) cpu.asid = []) : Own cpu st (takeAt st) := by
  have hst : StubRun cpu st.shadow (Stub.entry (Tlb.words st.orders) cpu.asid) st.cache
      st.cache := by
    rw [ho]
    exact .nil st.shadow.image (Shadow.PoolView.refl _) Hw.Fill.refl
  refine .takeResume hr ?_ hst
  rw [hw]
  rfl

def st0 : State :=
  State.fresh cpu len word old Hw.Cache.empty [] [some ((oldPool cpu old).zero 0)]
def st1 : State := switchAt st0
/-- The CPU's first entry, which flushes the VM. -/
def st2 : State := enterAt st1
def st3 : State := { st2 with exitRun := false }
def st4 : State := fillAt st3 va
def st5 : State := fillAt st4 va3
def st6 : State := switchAt st5
def st7 : State := fillAt st6 va
def st8 : State := enterAt st7
def st9 : State := { st8 with exitRun := false }
def st10 : State := { st9 with mode := .ring }
/-- The hand: `prepare_entry` publishes nothing to run, and the ring vCPU runs in the stub. -/
def st11 : State :=
  { st10.publish with word := Ring.ANSWERED, ring := .stub, seen := [some st10.publish.shadow] }
def st12 : State := takeAt st11
/-- EL0 reads 0x40_0000 on the ring vCPU. -/
def st13 : State := { st12 with hist := .access (untag va) .read (leaf &&& Hw.ADDR) :: st12.hist }
def st14 : State := { st13 with word := Ring.POSTED, ring := .stub }
def st15 : State := { st14 with mem := word1 }
/-- The fill of 0x40_1000 while the ring vCPU waits in the stub: one store, the leaf. -/
def st16 : State := fillAt st15 va2

/-- The pool image after that store, in `seen`. -/
def img : Shadow.State := st15.shadow.store 4 1 leaf2

/-- The leaf entry the CPU caches for 0x40_1000 from that image. -/
def entry2 : Hw.LeafEntry := ⟨cpu.asid, Hw.page va2, 3, leaf2⟩

def c17 : Hw.Cache := ⟨[entry2], []⟩

def st17 : State :=
  { st16 with cache := c17, seen := [] ++ some img :: st15.seen.takeWhile (·.isSome) }
/-- The answer: `prepare_entry` publishes nothing to run, and the DSB cuts `seen` to the image. -/
def st18 : State := { st17.publish with word := Ring.ANSWERED, seen := [some st17.publish.shadow] }
def st19 : State := takeAt st18
/-- EL0 reads 0x40_1000 on the ring vCPU, through the cached entry. -/
def st20 : State :=
  { st19 with hist := .access (untag va2) .read (leaf2 &&& Hw.ADDR) :: st19.hist }
def st21 : State := { st20 with word := Ring.POSTED, ring := .stub }
def st22 : State := { st21 with word := Ring.WITHDRAWN }
def st23 : State := { st22 with ring := .parked }
def st24 : State := { st23 with mode := .exit, word := Ring.IDLE }
/-- The fill of 0x4000_0000, with the ring vCPU parked: it re-levels the pool and maps nothing. -/
def st25 : State := fillAt st24 vaR

/-- The pool before that fill, which a walk may still read. -/
def was : Shadow.State := st17.publish.shadow

/-- The images the fill made, after each of its zeros. -/
def zeros25 : List (Option Shadow.State) :=
  images st24.shadow ((Shadow.Op.fill (memOf st24.len st24.mem) 0 vaR .read).acts st24.len
    st24.shadow)

/-- The leaf entry the CPU caches for 0x40_0000 from that pool, after the re-level. -/
def entryW : Hw.LeafEntry := ⟨cpu.asid, Hw.page va, 3, leaf⟩

/-- The walk, with both vCPUs stopped and the flush of the VM owed. -/
def st26 : State := { st25 with cache := ⟨[entryW, entry2], []⟩, seen := zeros25 ++ [some was] }
def st27 : State := enterAt st26
def st28 : State := { st27 with exitRun := false }
/-- The fill again, after the flush: it maps 0x4000_0000. -/
def st29 : State := fillAt st28 vaR
def st30 : State := enterAt st29
/-- EL0 reads 0x4000_0000 on the exit vCPU. -/
def st31 : State :=
  { st30 with hist := .access (untag vaR) .read (leaf2 &&& Hw.ADDR) :: st30.hist }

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
    Hw.read st12.shadow.image va 0 (cpu.root &&& Hw.ADDR) = some (desc 1) ∧
    Hw.read st12.shadow.image va 1 (desc 1 &&& Hw.ADDR) = some (desc 2) ∧
    Hw.read st12.shadow.image va 2 (desc 2 &&& Hw.ADDR) = some (desc 4) ∧
    Hw.read st12.shadow.image va 3 (desc 4 &&& Hw.ADDR) = some leaf ∧
    Hw.read img.image va2 0 (cpu.root &&& Hw.ADDR) = some (desc 1) ∧
    Hw.read img.image va2 1 (desc 1 &&& Hw.ADDR) = some (desc 2) ∧
    Hw.read img.image va2 2 (desc 2 &&& Hw.ADDR) = some (desc 4) ∧
    Hw.read img.image va2 3 (desc 4 &&& Hw.ADDR) = some leaf2 := by
  native_decide

/-- The values the steps' conditions read: evaluated by compiled code. -/
theorem vals : (Tlb.words st10.toPublish).vmFlush = false ∧
    Stub.entry (Tlb.words st11.orders) cpu.asid = [] ∧
    st15.shadow.wouldRelevel va2 = false ∧
    (Shadow.Op.fill (memOf st15.len st15.mem) 0 va2 .read).acts st15.len st15.shadow =
      [.store ⟨4, 1, leaf2⟩] ∧
    (Tlb.words st17.toPublish).vmFlush = false ∧
    Stub.entry (Tlb.words st18.orders) cpu.asid = [] ∧
    st24.shadow.wouldRelevel vaR = true ∧ st25.shadow.relevelled = true := by
  native_decide

instance (st : State) : Decidable (OwesVm st) := by
  unfold OwesVm
  infer_instance

/-- No flush of the VM is owed at the fills: evaluated by compiled code. -/
theorem free : ¬ OwesVm st3 ∧ ¬ OwesVm st4 ∧ ¬ OwesVm st6 ∧ ¬ OwesVm st15 ∧ ¬ OwesVm st21 ∧
    ¬ OwesVm st24 ∧ ¬ OwesVm st28 := by
  native_decide

/-- What the walk after the re-level reads in the pool from before it, what the pool holds after the
fill of 0x4000_0000 that maps, and the shadow's leaves: evaluated by compiled code. -/
theorem reads2 :
    Hw.read was.image va 0 (cpu.root &&& Hw.ADDR) = some (desc 1) ∧
    Hw.read was.image va 1 (desc 1 &&& Hw.ADDR) = some (desc 2) ∧
    Hw.read was.image va 2 (desc 2 &&& Hw.ADDR) = some (desc 4) ∧
    Hw.read was.image va 3 (desc 4 &&& Hw.ADDR) = some leaf ∧
    Hw.read st30.shadow.image vaR 0 (cpu.root &&& Hw.ADDR) = some (desc 1) ∧
    Hw.read st30.shadow.image vaR 1 (desc 1 &&& Hw.ADDR) = some (desc 2) ∧
    Hw.read st30.shadow.image vaR 2 (desc 2 &&& Hw.ADDR) = some (desc 3) ∧
    Hw.read st30.shadow.image vaR 3 (desc 3 &&& Hw.ADDR) = some leaf2 ∧
    Hw.isTable 2 (desc 3) = true ∧ Hw.inRange vaR = true ∧
    Hw.asPage 3 leaf2 (Hw.page vaR) = leaf2 ∧
    st25.shadow.leafOf (untag va) = none ∧ st25.shadow.leafOf (untag vaR) = none ∧
    st30.shadow.leafOf (untag va) = none := by
  native_decide

theorem own1 : Own cpu st0 st1 := switch_own st0 ⟨rfl, Or.inl rfl⟩
theorem own2 : Own cpu st1 st2 := enter_own st1 rfl rfl rfl (Or.inr rfl)
theorem own3 : Own cpu st2 st3 := .exit rfl
theorem own4 : Own cpu st3 st4 :=
  fill_own st3 va ⟨rfl, Or.inl rfl⟩ free.1 rfl fun h => absurd rfl h
theorem own5 : Own cpu st4 st5 :=
  fill_own st4 va3 ⟨rfl, Or.inl rfl⟩ free.2.1 rfl fun h => absurd rfl h
theorem own6 : Own cpu st5 st6 := switch_own st5 ⟨rfl, Or.inl rfl⟩
theorem own7 : Own cpu st6 st7 :=
  fill_own st6 va ⟨rfl, Or.inl rfl⟩ free.2.2.1 rfl fun h => absurd rfl h
theorem own8 : Own cpu st7 st8 := enter_own st7 rfl rfl rfl (Or.inr rfl)
theorem own9 : Own cpu st8 st9 := .exit rfl
theorem own10 : Own cpu st9 st10 := .startRing rfl rfl rfl rfl
theorem own11 : Own cpu st10 st11 := .hand rfl rfl rfl rfl vals.1
theorem own12 : Own cpu st11 st12 := take_own st11 rfl rfl vals.2.1

/-- EL0's translation of 0x40_0000 on the ring vCPU: a walk from TTBR0's base through the pool. -/
theorem fetch12 : Hw.Fetch st12.cache st12.shadow.image cpu.root cpu.asid va leaf :=
  Hw.Fetch.walk_eq 0 (cpu.root &&& Hw.ADDR) 3 (desc 4 &&& Hw.ADDR) leaf bits.1 .root
    (.down 0 _ (desc 1) 3 _ reads.1 bits.2.2.1
      (.down 1 _ (desc 2) 3 _ reads.2.1 bits.2.2.2.1
        (.down 2 _ (desc 4) 3 _ reads.2.2.1 bits.2.2.2.2.1 (.here 3 _))))
    reads.2.2.2.1 bits.2.2.2.2.2.1 bits.2.2.2.2.2.2.2.1

theorem own13 : Own cpu st12 st13 :=
  .access _ (Or.inr rfl) (Shadow.PoolView.refl _) fetch12 bits.2.2.2.2.2.2.2.2.2.2.1
theorem own14 : Own cpu st13 st14 := .post rfl rfl
theorem own15 : Own cpu st14 st15 := .kernelWrite word1
theorem own16 : Own cpu st15 st16 :=
  fill_own st15 va2 ⟨rfl, Or.inr (Or.inl rfl)⟩ free.2.2.2.1 rfl fun _ => vals.2.2.1

/-- The fill's one store makes `img`, the newest image of `seen`. -/
theorem seen16 : st16.seen = [] ++ some img :: st15.seen := by
  show images st15.shadow
    ((Shadow.Op.fill (memOf st15.len st15.mem) 0 va2 .read).acts st15.len st15.shadow) ++
      st15.seen = _
  rw [vals.2.2.2.1]
  rfl

/-- The CPU caches the leaf for 0x40_1000 by a walk over that image, from TTBR0's base. -/
theorem fill17 : Hw.Fill st16.cache img.image cpu.root cpu.asid c17 :=
  .leaf Hw.Cache.empty va2 0 _ 3 _ leaf2 (Hw.page va2) .refl bits.2.1 .root
    (.down 0 _ (desc 1) 3 _ reads.2.2.2.2.1 bits.2.2.1
      (.down 1 _ (desc 2) 3 _ reads.2.2.2.2.2.1 bits.2.2.2.1
        (.down 2 _ (desc 4) 3 _ reads.2.2.2.2.2.2.1 bits.2.2.2.2.1 (.here 3 _))))
    reads.2.2.2.2.2.2.2 bits.2.2.2.2.2.2.1 rfl

theorem own17 : Own cpu st16 st17 := by
  refine .hwFill ?_
  rw [seen16]
  exact .mk (Shadow.PoolView.refl img) fill17

theorem own18 : Own cpu st17 st18 := .answer rfl rfl rfl vals.2.2.2.2.1
theorem own19 : Own cpu st18 st19 := take_own st18 rfl rfl vals.2.2.2.2.2.1

/-- EL0's translation of 0x40_1000 on the ring vCPU: the entry cached from the image. -/
theorem fetch19 : Hw.Fetch st19.cache st19.shadow.image cpu.root cpu.asid va2 leaf2 := by
  have h : Hw.Fetch st19.cache st19.shadow.image cpu.root cpu.asid va2
      (Hw.asPage entry2.level entry2.desc entry2.vpn) :=
    .hit entry2 bits.2.1 (List.mem_singleton_self _) bits.2.2.2.2.2.2.2.2.2.1
  rwa [bits.2.2.2.2.2.2.2.2.1] at h

theorem own20 : Own cpu st19 st20 :=
  .access _ (Or.inr rfl) (Shadow.PoolView.refl _) fetch19 bits.2.2.2.2.2.2.2.2.2.2.2
theorem own21 : Own cpu st20 st21 := .post rfl rfl
theorem own22 : Own cpu st21 st22 := .withdraw .kernel rfl
theorem own23 : Own cpu st22 st23 := .park rfl rfl
theorem own24 : Own cpu st23 st24 := .reclaimStop rfl rfl rfl (Or.inl rfl)
theorem own25 : Own cpu st24 st25 :=
  fill_own st24 vaR ⟨rfl, Or.inl rfl⟩ free.2.2.2.2.2.1 rfl fun h => absurd rfl h

/-- CPU 0 owes a flush of the VM after the re-level. -/
theorem owes25 : OwesVm st25 := Or.inr (Or.inl vals.2.2.2.2.2.2.2)

/-- The CPU caches the leaf for 0x40_0000 by a walk over the pool from before the re-level. -/
theorem fill26 : Hw.Fill st25.cache was.image cpu.root cpu.asid ⟨[entryW, entry2], []⟩ :=
  .leaf c17 va 0 _ 3 _ leaf (Hw.page va) .refl bits.1 .root
    (.down 0 _ (desc 1) 3 _ reads2.1 bits.2.2.1
      (.down 1 _ (desc 2) 3 _ reads2.2.1 bits.2.2.2.1
        (.down 2 _ (desc 4) 3 _ reads2.2.2.1 bits.2.2.2.2.1 (.here 3 _))))
    reads2.2.2.2.1 bits.2.2.2.2.2.1 rfl

theorem own26 : Own cpu st25 st26 :=
  .hwFill (.mk (newer := zeros25) (older := []) (Shadow.PoolView.refl was) fill26)
theorem own27 : Own cpu st26 st27 := enter_own st26 rfl rfl rfl (Or.inl (toPublish_vm owes25))
theorem own28 : Own cpu st27 st28 := .exit rfl
theorem own29 : Own cpu st28 st29 :=
  fill_own st28 vaR ⟨rfl, Or.inl rfl⟩ free.2.2.2.2.2.2 rfl fun h => absurd rfl h
theorem own30 : Own cpu st29 st30 := enter_own st29 rfl rfl rfl (Or.inr rfl)

/-- EL0's translation of 0x4000_0000 on the exit vCPU: a walk through the re-levelled pool. -/
theorem fetch30 : Hw.Fetch st30.cache st30.shadow.image cpu.root cpu.asid vaR leaf2 := by
  obtain ⟨-, -, -, -, h0, h1, h2, h3, ht, hr, hp, -⟩ := reads2
  exact Hw.Fetch.walk_eq 0 (cpu.root &&& Hw.ADDR) 3 (desc 3 &&& Hw.ADDR) leaf2 hr .root
    (.down 0 _ (desc 1) 3 _ h0 bits.2.2.1 (.down 1 _ (desc 2) 3 _ h1 bits.2.2.2.1
      (.down 2 _ (desc 3) 3 _ h2 ht (.here 3 _)))) h3 bits.2.2.2.2.2.2.1 hp

theorem own31 : Own cpu st30 st31 :=
  .access _ (Or.inl rfl) (Shadow.PoolView.refl _) fetch30 bits.2.2.2.2.2.2.2.2.2.2.2

/-! The same trace on the lane: CPU 0 takes each step, CPU 1 stays as it was made, and owes its
first flush of the VM all along. -/

theorem step_of {i : Fin lane.n} {L : Smp.State lane.n} {st st' : State} (hv : L.view i = st)
    (ho : Own (lane.k i) st st') (hlen : st'.len = L.len) : Smp.Step lane L (L.set i st') :=
  .cpu i (by rw [hv]; exact ho) hlen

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
def L25 : Smp.State lane.n := L24.set c0 st25
def L26 : Smp.State lane.n := L25.set c0 st26
def L27 : Smp.State lane.n := L26.set c0 st27
def L28 : Smp.State lane.n := L27.set c0 st28
def L29 : Smp.State lane.n := L28.set c0 st29
def L30 : Smp.State lane.n := L29.set c0 st30
def L31 : Smp.State lane.n := L30.set c0 st31

theorem lane0 : Smp.Reach lane L0 :=
  .init len word Hw.Cache.empty (fun _ => old)
    (fun i => by
      show old.size = (if i.val = 0 then cpu else cpu1).pages
      split <;> exact Array.size_replicate ..)
    (fun _ q hq => by rw [(Array.mem_replicate.mp hq).2, Array.size_replicate]; rfl)

theorem lane1 : Smp.Reach lane L1 := .step lane0 (step_of rfl own1 rfl)
theorem lane2 : Smp.Reach lane L2 := .step lane1 (step_of (Smp.view_set_self _ _ rfl) own2 rfl)

/-- CPU 0's first entry is the lane's first flush of the VM. -/
theorem flushed2 : Smp.Flushed lane L2 :=
  .first c0 lane2 (by
    rw [show L2.view c0 = st2 from Smp.view_set_self _ _ rfl]
    rintro (h | h | h)
    · cases h
    · cases h
    · cases h)

theorem lane3 : Smp.Flushed lane L3 := .step flushed2 (step_of (Smp.view_set_self _ _ rfl) own3 rfl)
theorem lane4 : Smp.Flushed lane L4 := .step lane3 (step_of (Smp.view_set_self _ _ rfl) own4 rfl)
theorem lane5 : Smp.Flushed lane L5 := .step lane4 (step_of (Smp.view_set_self _ _ rfl) own5 rfl)
theorem lane6 : Smp.Flushed lane L6 := .step lane5 (step_of (Smp.view_set_self _ _ rfl) own6 rfl)
theorem lane7 : Smp.Flushed lane L7 := .step lane6 (step_of (Smp.view_set_self _ _ rfl) own7 rfl)
theorem lane8 : Smp.Flushed lane L8 := .step lane7 (step_of (Smp.view_set_self _ _ rfl) own8 rfl)
theorem lane9 : Smp.Flushed lane L9 := .step lane8 (step_of (Smp.view_set_self _ _ rfl) own9 rfl)
theorem lane10 : Smp.Flushed lane L10 := .step lane9 (step_of (Smp.view_set_self _ _ rfl) own10 rfl)
theorem lane11 : Smp.Flushed lane L11 :=
  .step lane10 (step_of (Smp.view_set_self _ _ rfl) own11 rfl)
theorem lane12 : Smp.Flushed lane L12 :=
  .step lane11 (step_of (Smp.view_set_self _ _ rfl) own12 rfl)
theorem lane13 : Smp.Flushed lane L13 :=
  .step lane12 (step_of (Smp.view_set_self _ _ rfl) own13 rfl)
theorem lane14 : Smp.Flushed lane L14 :=
  .step lane13 (step_of (Smp.view_set_self _ _ rfl) own14 rfl)
theorem lane15 : Smp.Flushed lane L15 :=
  .step lane14 (step_of (Smp.view_set_self _ _ rfl) own15 rfl)
theorem lane16 : Smp.Flushed lane L16 :=
  .step lane15 (step_of (Smp.view_set_self _ _ rfl) own16 rfl)
theorem lane17 : Smp.Flushed lane L17 :=
  .step lane16 (step_of (Smp.view_set_self _ _ rfl) own17 rfl)
theorem lane18 : Smp.Flushed lane L18 :=
  .step lane17 (step_of (Smp.view_set_self _ _ rfl) own18 rfl)
theorem lane19 : Smp.Flushed lane L19 :=
  .step lane18 (step_of (Smp.view_set_self _ _ rfl) own19 rfl)
theorem lane20 : Smp.Flushed lane L20 :=
  .step lane19 (step_of (Smp.view_set_self _ _ rfl) own20 rfl)
theorem lane21 : Smp.Flushed lane L21 :=
  .step lane20 (step_of (Smp.view_set_self _ _ rfl) own21 rfl)
theorem lane22 : Smp.Flushed lane L22 :=
  .step lane21 (step_of (Smp.view_set_self _ _ rfl) own22 rfl)
theorem lane23 : Smp.Flushed lane L23 :=
  .step lane22 (step_of (Smp.view_set_self _ _ rfl) own23 rfl)
theorem lane24 : Smp.Flushed lane L24 :=
  .step lane23 (step_of (Smp.view_set_self _ _ rfl) own24 rfl)
theorem lane25 : Smp.Flushed lane L25 :=
  .step lane24 (step_of (Smp.view_set_self _ _ rfl) own25 rfl)
/- Checking that the later steps keep the memory's length unfolds the whole trace, hence the larger
depth. -/
set_option maxRecDepth 8192 in
theorem lane26 : Smp.Flushed lane L26 :=
  .step lane25 (step_of (Smp.view_set_self _ _ rfl) own26 rfl)
set_option maxRecDepth 8192 in
theorem lane27 : Smp.Flushed lane L27 :=
  .step lane26 (step_of (Smp.view_set_self _ _ rfl) own27 rfl)
set_option maxRecDepth 8192 in
theorem lane28 : Smp.Flushed lane L28 :=
  .step lane27 (step_of (Smp.view_set_self _ _ rfl) own28 rfl)
set_option maxRecDepth 8192 in
theorem lane29 : Smp.Flushed lane L29 :=
  .step lane28 (step_of (Smp.view_set_self _ _ rfl) own29 rfl)
set_option maxRecDepth 8192 in
theorem lane30 : Smp.Flushed lane L30 :=
  .step lane29 (step_of (Smp.view_set_self _ _ rfl) own30 rfl)
set_option maxRecDepth 8192 in
theorem lane31 : Smp.Flushed lane L31 :=
  .step lane30 (step_of (Smp.view_set_self _ _ rfl) own31 rfl)

/-- CPU 0's own model reaches each state of the trace. -/
theorem reach_c0 {L : Smp.State lane.n} {st : State} (h : Smp.Reach lane L) (hv : L.view c0 = st) :
    Reach cpu st := by
  have h' := Smp.reach_view h c0
  rw [hv] at h'
  exact h'

/-! The theorems on the trace. -/

/-- L3.e in ring mode: after the hand and the take, CPU 0's EL0 runs on the ring vCPU and
translates 0x40_0000 with its shadow's leaf for it. -/
example : (L12.cpu c0).shadow.leafOf (untag va) = some leaf :=
  l3_no_stale lane lane12.reach c0 (Or.inr rfl) (Shadow.PoolView.refl _) fetch12

/-- `ring_handover` at that take, from the stub to EL0: it takes the answer and leaves no order
unrun. -/
example : st11.word = Ring.ANSWERED ∧ st12.word = Ring.IDLE ∧ st12.orders = .none :=
  have h := (ring_handover (reach_c0 lane11.reach (Smp.view_set_self _ _ rfl))).2.2.2
  have h := (h _ (.own own12)).2.1 nofun rfl
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- L3.g in ring mode: that read was legal, by the fill before it. -/
example : Legal st12.hist (untag va) .read (leaf &&& Hw.ADDR) :=
  l3_legal_tlb lane lane13.reach c0 [] _ _ _ _ rfl

/-- The walk the CPU made over an image in `seen` while the ring vCPU waited, before the answer:
the image is in `seen`, and the entry it cached is of CPU 0's ASID and not global
(`l3_owing_walks`), so CPU 1, whose ASID differs, never uses it, and CPU 1 sees CPU 0's steps as a
run of its own, in exit mode (`Smp.reach_view`). -/
example : some img ∈ st16.seen ∧ (entry2.asid = cpu.asid ∧ Hw.global entry2.desc = false) ∧
    cpu1.asid ≠ cpu.asid ∧ Reach cpu1 (L25.view c1) ∧ (L25.cpu c1).mode = .exit := by
  refine ⟨by rw [seen16]; exact List.mem_cons_self .., ?_, by decide,
    Smp.reach_view lane25.reach c1, rfl⟩
  have hv : L16.view c0 = st16 := Smp.view_set_self _ _ rfl
  rcases ((l3_owing_walks lane lane16 c0).2 st17 (by rw [hv]; exact own17)).1 entry2
    (List.mem_singleton_self _) with h | h
  · cases h
  · exact h

/-- L3.e through the TLB: after the answer and the take, CPU 0's EL0 translates 0x40_1000 with the
entry cached from the image, its shadow's leaf. -/
example : (L19.cpu c0).shadow.leafOf (untag va2) = some leaf2 :=
  l3_no_stale lane lane19.reach c0 (Or.inr rfl) (Shadow.PoolView.refl _) fetch19

/-- L3.g on that read. -/
example : Legal st19.hist (untag va2) .read (leaf2 &&& Hw.ADDR) :=
  l3_legal_tlb lane lane20.reach c0 [] _ _ _ _ rfl

/-- The fill of 0x4000_0000 after the ring's leave re-levels the pool: the shadow before it holds
the invariant, and `would_relevel_exact` makes the code's `would_relevel` (true here) its choice to
re-level. -/
example : Shadow.Inv len st24.shadow ∧ st24.shadow.wouldRelevel vaR = true ∧
    st24.shadow.relevels vaR = true := by
  have hinv : Shadow.Inv len st24.shadow :=
    (reach_good (reach_c0 lane24.reach (Smp.view_set_self _ _ rfl))).inv
  exact ⟨hinv, vals.2.2.2.2.2.2.1,
    ((would_relevel_exact hinv.1.shape vaR).1).symm.trans vals.2.2.2.2.2.2.1⟩

/-- `ring_quiet_owing_vm` after the re-level and the walk over the old pool: CPU 0 owes a flush of
the VM, its ring vCPU is parked and its exit vCPU stopped, and the exit entry that follows leaves
only what the CPU filled after the flush. -/
example : st26.ring = .parked ∧ st26.exitRun = false ∧ st27.exitRun = true ∧
    ∃ pool, Shadow.PoolView st26.shadow pool ∧
      Hw.Fill Hw.Cache.empty pool cpu.root cpu.asid st27.cache := by
  obtain ⟨h1, h2, h3⟩ := ring_quiet_owing_vm (reach_c0 lane26.reach (Smp.view_set_self _ _ rfl))
    owes25
  obtain ⟨h4, -, -, h5⟩ := (h3 st27 (.own own27)).2 (Or.inl rfl)
  exact ⟨h1, h2, h4, h5⟩

theorem owesL26 : OwesVm (L26.view c0) := by
  rw [show L26.view c0 = st26 from Smp.view_set_self _ _ rfl]
  exact owes25

/-- The walk after the re-level (`l3_owing_walks`). CPU 0 owes a flush of the VM, and its TLBs hold
a leaf for 0x40_0000 that its walk read in the pool from before the re-level, where its shadow has
none any more. The walk was harmless: the pool is some state with the shadow's invariant with words
zeroed, and the leaf is of CPU 0's ASID and not global, so CPU 1 cannot use it. -/
example : OwesVm (L26.view c0) ∧ entryW ∈ L26.cache.leaves ∧
    (L26.cpu c0).shadow.leafOf (untag va) = none ∧
    (∃ len0 s0, Shadow.Inv len0 s0 ∧ Shadow.Zeroed (L26.cpu c0).shadow s0) ∧
    entryW.asid = cpu.asid ∧ Hw.global entryW.desc = false := by
  have hv : L25.view c0 = st25 := Smp.view_set_self _ _ rfl
  refine ⟨owesL26, List.mem_cons_self .., reads2.2.2.2.2.2.2.2.2.2.2.2.1, ?_, ?_⟩
  · obtain ⟨len0, s0, h1, h2, -⟩ := (l3_owing_walks lane lane26 c0).1 owesL26
    exact ⟨len0, s0, h1, h2⟩
  · rcases ((l3_owing_walks lane lane25 c0).2 st26 (by rw [hv]; exact own26)).1 entryW
      (List.mem_cons_self ..) with h | h
    · have h' : entryW ∈ c17.leaves := h
      have hne : Hw.page va ≠ Hw.page va2 := by decide
      exact absurd (congrArg Hw.LeafEntry.vpn (List.mem_singleton.mp h')) hne
    · exact h

set_option maxRecDepth 8192 in
/-- L3.f on the trace: CPU 0 was made with no leaf and owing a flush of the VM; after the re-level
it owes one again, and the lane's step that lets its EL0 run is the exit entry, whose stub flushes
the VM: what the cache holds after it, it filled after the flush. -/
example : ((L0.cpu c0).shadow.leafOf va = none ∧ OwesVm (L0.view c0)) ∧
    ∃ pool, Shadow.PoolView (L26.cpu c0).shadow pool ∧
      Hw.Fill Hw.Cache.empty pool cpu.root cpu.asid st27.cache := by
  refine ⟨(l3_remap_reset lane).1 c0 len word old Hw.Cache.empty [] _ va, ?_⟩
  obtain ⟨-, -, h⟩ := (l3_remap_reset lane).2 lane26.reach c0 owesL26
  rcases h L27 (step_of (Smp.view_set_self _ _ rfl) own27 rfl) with ⟨h1, -⟩ | ⟨-, -, h2⟩
  · cases h1
  · exact h2

/-- L3.f after a remap of that lane, with every vCPU stopped: CPU 0 owes a flush of the VM still,
and the remap wrote only zeros into its pool. -/
example : OwesVm ((L26.remap lane 0x4000 word).view c0) ∧
    Shadow.Zeroed ((L26.remap lane 0x4000 word).cpu c0).shadow (L26.cpu c0).shadow := by
  have hstop : ∀ i, (L26.cpu i).exitRun = false ∧ (L26.cpu i).ring = .parked := by
    intro i
    obtain rfl | rfl : i = c0 ∨ i = c1 := by
      have := i.isLt
      have h2 : lane.n = 2 := rfl
      rcases Nat.lt_or_ge i.val 1 with h | h
      · exact Or.inl (Fin.ext (show i.val = 0 by omega))
      · exact Or.inr (Fin.ext (show i.val = 1 by omega))
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  obtain ⟨-, -, h⟩ := (l3_remap_reset lane).2 lane26.reach c0 owesL26
  rcases h _ (.remap 0x4000 word hstop) with ⟨-, -, h1, h2⟩ | ⟨h1, -⟩
  · exact ⟨h1, h2⟩
  · cases h1

/-- L3.e after the re-level and the flush: CPU 0's EL0 translates 0x4000_0000 with the leaf the fill
after the flush mapped, and 0x40_0000, whose old leaf the flush removed, with nothing. -/
example : (L30.cpu c0).shadow.leafOf (untag vaR) = some leaf2 ∧
    ∀ d, ¬ Hw.Fetch L30.cache (L30.cpu c0).shadow.image cpu.root cpu.asid va d := by
  refine ⟨l3_no_stale lane lane30.reach c0 (Or.inl rfl) (Shadow.PoolView.refl _) fetch30,
    fun d hf => ?_⟩
  have h := l3_no_stale lane lane30.reach c0 (Or.inl rfl) (Shadow.PoolView.refl _) hf
  have h' : st30.shadow.leafOf (untag va) = some d := h
  rw [reads2.2.2.2.2.2.2.2.2.2.2.2.2.2] at h'
  cases h'

/-- L3.g on EL0's read of 0x4000_0000. -/
example : Legal st30.hist (untag vaR) .read (leaf2 &&& Hw.ADDR) :=
  l3_legal_tlb lane lane31.reach c0 [] _ _ _ _ rfl

example : leaf &&& Hw.ADDR = 0x4000 ∧ leaf2 &&& Hw.ADDR = 0x7000 := by decide

/-! A walk in the middle of a fill. From `st21`, where the ring vCPU waits after its second post,
the host fills 0x60_0000. That needs a leaf table: pool page 3, free since the switch, which still
holds the leaf words it had before. The fill stores 512 zeros into page 3, runs `alloc`'s `dsb
ishst`, links page 3 from page 2, and stores two leaves. The CPU walks the pool between the link and
the leaves, and caches the walk entry to page 3; EL0 then translates 0x60_0000 below that entry. -/

def sFill : State := fillAt st21 va3

/-- The pool after the fill's store that links page 3, before its leaves. -/
def mid : Shadow.State := (st21.shadow.apply (Shadow.zeroStores 3)).store 2 3 (desc 3)

/-- The walk entry the CPU caches from `mid`. -/
def entry3 : Hw.WalkEntry := ⟨cpu.asid, 2, Hw.prefixAt va3 2, desc 3 &&& Hw.ADDR⟩

/-- After the walk: `seen` ends at the barrier, so no walk reads page 3 from before its zeros. -/
def sMid : State :=
  { sFill with
    cache := ⟨[entry2], [entry3]⟩
    seen := [some ((mid.store 3 0 leaf).store 3 1 leaf2), some (mid.store 3 0 leaf), some mid] }

def sAns : State := { sMid.publish with word := Ring.ANSWERED, seen := [some sMid.publish.shadow] }
def sRun : State := takeAt sAns

/-- What the fill does to the pool, in order: evaluated by compiled code. -/
theorem actsFill : (Shadow.Op.fill (memOf st21.len st21.mem) 0 va3 .read).acts st21.len
    st21.shadow = (Shadow.zeroStores 3).map .store ++
      [.dsb, .store ⟨2, 3, desc 3⟩, .store ⟨3, 0, leaf⟩, .store ⟨3, 1, leaf2⟩] := by
  native_decide

/-- The values the walks and the steps' conditions read: evaluated by compiled code. -/
theorem valsMid : st21.shadow.wouldRelevel va3 = false ∧ st21.shadow.load 3 0 = leaf ∧
    mid.load 3 0 = 0 ∧ Hw.inRange va3 = true ∧
    Hw.read mid.image va3 0 (cpu.root &&& Hw.ADDR) = some (desc 1) ∧
    Hw.read mid.image va3 1 (desc 1 &&& Hw.ADDR) = some (desc 2) ∧
    Hw.read mid.image va3 2 (desc 2 &&& Hw.ADDR) = some (desc 3) ∧
    Hw.isTable 2 (desc 3) = true ∧ entry3.covers cpu.asid va3 = true ∧
    (Tlb.words sMid.toPublish).vmFlush = false ∧
    Stub.entry (Tlb.words sAns.orders) cpu.asid = [] ∧
    Hw.read sRun.shadow.image va3 3 (desc 3 &&& Hw.ADDR) = some leaf ∧
    Hw.asPage 3 leaf (Hw.page va3) = leaf := by
  native_decide

/-- The images the fill leaves, newest first: the two leaves' and the link's, the barrier, and the
512 of page 3's zeros before it. -/
theorem seenFill : sFill.seen =
    [some ((mid.store 3 0 leaf).store 3 1 leaf2), some (mid.store 3 0 leaf)] ++ some mid ::
      (none :: ((Shadow.actImages st21.shadow ((Shadow.zeroStores 3).map .store)).reverse ++
        st21.seen)) := by
  show images st21.shadow ((Shadow.Op.fill (memOf st21.len st21.mem) 0 va3 .read).acts st21.len
    st21.shadow) ++ st21.seen = _
  rw [actsFill, images, Img.actImages_append, Shadow.Act.stores_map]
  simp [Shadow.actImages, mid]

theorem ownFill : Own cpu st21 sFill :=
  fill_own st21 va3 ⟨rfl, Or.inr (Or.inl rfl)⟩ free.2.2.2.2.1 rfl fun _ => valsMid.1

theorem ownMid : Own cpu sFill sMid := by
  obtain ⟨-, -, -, hr, h0, h1, h2, ht, -⟩ := valsMid
  refine .hwFill ?_
  rw [seenFill]
  exact .mk (Shadow.PoolView.refl mid) (.table _ va3 0 _ 2 _ (desc 3) .refl hr .root
    (.down 0 _ (desc 1) 2 _ h0 bits.2.2.1 (.down 1 _ (desc 2) 2 _ h1 bits.2.2.2.1 (.here 2 _)))
    h2 ht)

theorem ownAns : Own cpu sMid sAns := .answer rfl rfl rfl valsMid.2.2.2.2.2.2.2.2.2.1
theorem ownRun : Own cpu sAns sRun := take_own sAns rfl rfl valsMid.2.2.2.2.2.2.2.2.2.2.1

def LFill : Smp.State lane.n := L21.set c0 sFill
def LMid : Smp.State lane.n := LFill.set c0 sMid
def LAns : Smp.State lane.n := LMid.set c0 sAns
def LRun : Smp.State lane.n := LAns.set c0 sRun

theorem laneFill : Smp.Flushed lane LFill :=
  .step lane21 (step_of (Smp.view_set_self _ _ rfl) ownFill rfl)
theorem laneMid : Smp.Flushed lane LMid :=
  .step laneFill (step_of (Smp.view_set_self _ _ rfl) ownMid rfl)
theorem laneAns : Smp.Flushed lane LAns :=
  .step laneMid (step_of (Smp.view_set_self _ _ rfl) ownAns rfl)
theorem laneRun : Smp.Flushed lane LRun :=
  .step laneAns (step_of (Smp.view_set_self _ _ rfl) ownRun rfl)

/-- The invariant (`RSys.reach_rgood`) after the walk over the middle image: page 3 held an old leaf
before the fill and holds zeros in the image the CPU read; no barrier and no older image is left for
its walks; and the entry it cached links a pool page with the level the walk expects there. -/
example : st21.shadow.load 3 0 = leaf ∧ mid.load 3 0 = 0 ∧ none ∈ sFill.seen ∧
    none ∉ sMid.seen ∧ Sys.Placed sMid.shadow entry3 := by
  obtain ⟨-, hold, hzero, hr, -, -, -, -, hc, hvm, -⟩ := valsMid
  refine ⟨hold, hzero, by rw [seenFill]; simp, by simp [sMid], ?_⟩
  have hg := reach_rgood (reach_c0 laneMid.reach (Smp.view_set_self _ _ rfl))
  refine (hg.walks entry3 (List.mem_singleton_self _) ⟨va3, hr, hc⟩).2.resolve_right fun h => ?_
  rw [h] at hvm
  cases hvm

/-- `ring_fill_walks` on that image: it is the pool after one of the prefixes of the fill's stores
(`actImages_prefix`, `acts_stores`), so a walk over it from the root that ends in a leaf ends in a
page at the last level that is not global. -/
example {v : Word} {k' : Nat} {t' d : Word}
    (hw : Hw.Walks mid.image v 0 st21.shadow.poolIpa k' t')
    (hr : Hw.read mid.image v k' t' = some d) (hl : Hw.isLeaf k' d = true) :
    k' = 3 ∧ Hw.global d = false := by
  have hinv : Shadow.Inv len st21.shadow :=
    (reach_good (reach_c0 lane21.reach (Smp.view_set_self _ _ rfl))).inv
  let op : Shadow.Op := .fill (memOf st21.len st21.mem) 0 va3 .read
  have hmem : some mid ∈ Shadow.actImages st21.shadow (op.acts len st21.shadow) := by
    show some mid ∈ Shadow.actImages st21.shadow (op.acts st21.len st21.shadow)
    rw [show op.acts st21.len st21.shadow = _ from actsFill, Img.actImages_append,
      Shadow.Act.stores_map]
    simp [Shadow.actImages, mid]
  obtain ⟨n, hn⟩ := Shadow.actImages_prefix _ _ _ hmem
  rw [Shadow.acts_stores] at hn
  rw [hn] at hw hr
  obtain ⟨-, -, -, -, h⟩ := (ring_fill_walks hinv (op := op) valsMid.1 n).1 (p := 0)
    (Or.inl ⟨rfl, rfl⟩) (Nat.zero_le _) (by simp) hw
  exact ⟨(h d hr hl).1, (h d hr hl).2.1⟩

/-- L3.e below that entry: after the answer and the take, CPU 0's EL0 translates 0x60_0000 by a walk
that starts at page 3, and gets its shadow's leaf. -/
example : (LRun.cpu c0).shadow.leafOf (untag va3) = some leaf := by
  obtain ⟨-, -, -, hr, -, -, -, -, hc, -, -, h3, hp⟩ := valsMid
  exact l3_no_stale lane laneRun.reach c0 (Or.inr rfl) (Shadow.PoolView.refl _)
    (Hw.Fetch.walk_eq 3 (desc 3 &&& Hw.ADDR) 3 _ leaf hr
      (.cached entry3 (List.mem_singleton_self _) hc) (.here 3 _) h3 bits.2.2.2.2.2.1 hp)

/-! A walk below a cached walk entry after a re-level. From `st24`, with both vCPUs stopped, the CPU
walks for 0x40_0000 as far as the link to its leaf table, pool page 4, and caches that walk entry.
The host then fills 0x4000_0000, which re-levels the pool: page 4 has no level any more, and the
root links nothing. While the flush of the VM is owed the CPU walks on below the cached entry, over
the pool as it is now, and caches the leaf that page 4 still holds. -/

/-- The walk entry to pool page 4, cached before the re-level. -/
def entry4 : Hw.WalkEntry := ⟨cpu.asid, 2, Hw.prefixAt va 2, desc 4 &&& Hw.ADDR⟩

def sLink : State := { st24 with cache := ⟨[entry2], [entry4]⟩, seen := [some was] }
/-- The fill that re-levels: 512 zeros into the root. -/
def sLev : State := fillAt sLink vaR

/-- The pool after the last of those zeros, the newest image of `seen`. -/
def now : Shadow.State := (sLink.shadow.apply (Shadow.zeroStores 0).dropLast).store 0 511 0

/-- The walk below `entry4`, with both vCPUs stopped and the flush of the VM owed. -/
def sBelow : State :=
  { sLev with
    cache := ⟨[entryW, entry2], [entry4]⟩
    seen := [] ++ some now :: sLev.seen.tail.takeWhile (·.isSome) }

/-- What the fill does to the pool: evaluated by compiled code. -/
theorem actsLev : (Shadow.Op.fill (memOf sLink.len sLink.mem) 0 vaR .read).acts sLink.len
    sLink.shadow = (Shadow.zeroStores 0).dropLast.map .store ++ [.store ⟨0, 511, 0⟩] := by
  native_decide

/-- The values the walks and the steps' conditions read, page 4's levels and the root's entry after
the re-level: evaluated by compiled code. -/
theorem valsLev : ¬ OwesVm sLink ∧ sLev.shadow.relevelled = true ∧
    entry4.covers cpu.asid va = true ∧
    Hw.read sLev.shadow.image va 0 (cpu.root &&& Hw.ADDR) = some 0 ∧
    Hw.read now.image va 3 (desc 4 &&& Hw.ADDR) = some leaf ∧
    (desc 4 &&& Hw.ADDR).toNat = cpu.poolIpa.toNat + 4 * 4096 ∧
    4 ∉ sLev.shadow.fr 0 ∧ 4 ∉ sLev.shadow.us 0 ∧ sLev.shadow.poolIpa = cpu.poolIpa ∧
    sLev.shadow.leafOf (untag va) = none := by
  native_decide

theorem seenLev : sLev.seen = [] ++ some now :: sLev.seen.tail := by
  have h : ∃ l, sLev.seen = some now :: l := by
    refine ⟨(Shadow.actImages sLink.shadow ((Shadow.zeroStores 0).dropLast.map .store)).reverse ++
      [some was], ?_⟩
    show images sLink.shadow ((Shadow.Op.fill (memOf sLink.len sLink.mem) 0 vaR .read).acts
      sLink.len sLink.shadow) ++ sLink.seen = _
    rw [actsLev, images, Img.actImages_append, Shadow.Act.stores_map]
    simp only [Shadow.actImages, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, now]
    rfl
  obtain ⟨l, h⟩ := h
  rw [h]
  rfl

theorem ownLink : Own cpu st24 sLink :=
  .hwFill (.mk (newer := []) (older := []) (Shadow.PoolView.refl was)
    (.table c17 va 0 _ 2 _ (desc 4) .refl bits.1 .root
      (.down 0 _ (desc 1) 2 _ reads2.1 bits.2.2.1 (.down 1 _ (desc 2) 2 _ reads2.2.1 bits.2.2.2.1
        (.here 2 _))) reads2.2.2.1 bits.2.2.2.2.1))

theorem ownLev : Own cpu sLink sLev :=
  fill_own sLink vaR ⟨rfl, Or.inl rfl⟩ valsLev.1 rfl fun h => absurd rfl h

/-- The walk starts at page 4, below `entry4`, and reads the pool after the re-level. -/
theorem ownBelow : Own cpu sLev sBelow := by
  obtain ⟨-, -, hc, -, hr, -⟩ := valsLev
  refine .hwFill ?_
  rw [seenLev]
  exact .mk (Shadow.PoolView.refl now) (.leaf _ va 3 (desc 4 &&& Hw.ADDR) 3 _ leaf (Hw.page va)
    .refl bits.1 (.cached entry4 (List.mem_singleton_self _) hc) (.here 3 _) hr bits.2.2.2.2.2.1
    rfl)

def LLink : Smp.State lane.n := L24.set c0 sLink
def LLev : Smp.State lane.n := LLink.set c0 sLev
def LBelow : Smp.State lane.n := LLev.set c0 sBelow

theorem laneLink : Smp.Flushed lane LLink :=
  .step lane24 (step_of (Smp.view_set_self _ _ rfl) ownLink rfl)
set_option maxRecDepth 8192 in
theorem laneLev : Smp.Flushed lane LLev :=
  .step laneLink (step_of (Smp.view_set_self _ _ rfl) ownLev rfl)
set_option maxRecDepth 8192 in
theorem laneBelow : Smp.Flushed lane LBelow :=
  .step laneLev (step_of (Smp.view_set_self _ _ rfl) ownBelow rfl)

/-- `l3_owing_walks` on that walk. CPU 0 owes a flush of the VM and holds a walk entry to page 4,
which its shadow gives no level any more; a walk from the root finds 0 at once. The theorem gives a
state with the shadow's invariant, of which the pool is a copy with words zeroed, in which the entry
links a page with the level the walk expects; and the leaf the walk below it cached is of CPU 0's
ASID and not global, so CPU 1 cannot use it. -/
example : OwesVm (LBelow.view c0) ∧ entry4 ∈ LBelow.cache.walks ∧ entryW ∈ LBelow.cache.leaves ∧
    ¬ Sys.Placed (LBelow.cpu c0).shadow entry4 ∧
    Hw.read (LBelow.cpu c0).shadow.image va 0 (cpu.root &&& Hw.ADDR) = some 0 ∧
    (LBelow.cpu c0).shadow.leafOf (untag va) = none ∧
    (∃ len0 s0, Shadow.Inv len0 s0 ∧ Shadow.Zeroed (LBelow.cpu c0).shadow s0 ∧
      Sys.Placed s0 entry4) ∧
    entryW.asid = cpu.asid ∧ Hw.global entryW.desc = false := by
  obtain ⟨-, hrel, hc, hroot, -, htab, hfr, hus, hipa, hnone⟩ := valsLev
  have hv : LLev.view c0 = sLev := Smp.view_set_self _ _ rfl
  have howes : OwesVm (LBelow.view c0) := by
    rw [show LBelow.view c0 = sBelow from Smp.view_set_self _ _ rfl]
    exact Or.inr (Or.inl hrel)
  refine ⟨howes, List.mem_singleton_self _, List.mem_cons_self .., ?_, hroot, hnone, ?_,
    ?_⟩
  · rintro ⟨-, p, hp, ht⟩
    have ht' : (desc 4 &&& Hw.ADDR).toNat = sLev.shadow.poolIpa.toNat + p * 4096 := ht
    rw [htab, hipa] at ht'
    obtain rfl : p = 4 := by omega
    rcases hp with ⟨h, -⟩ | h | h
    · cases h
    · exact hfr h
    · exact hus h
  · obtain ⟨len0, s0, h1, h2, h3⟩ := (l3_owing_walks lane laneBelow c0).1 howes
    exact ⟨len0, s0, h1, h2, h3 entry4 (List.mem_singleton_self _) ⟨va, bits.1, hc⟩⟩
  · rcases ((l3_owing_walks lane laneLev c0).2 sBelow (by rw [hv]; exact ownBelow)).1 entryW
      (List.mem_cons_self ..) with h | h
    · have h' : entryW ∈ [entry2] := h
      have hne : Hw.page va ≠ Hw.page va2 := by decide
      exact absurd (congrArg Hw.LeafEntry.vpn (List.mem_singleton.mp h')) hne
    · exact h

/-! CPU 1 runs too. From `L13`, where CPU 0's EL0 runs on its ring vCPU with no leaf for 0x40_1000,
the kernel maps 0x40_1000, and CPU 1 switches to the tables, fills it, enters by exit and caches its
leaf in the TLBs both CPUs share. -/

/-- CPU 1's TLB entry for 0x40_1000. -/
def entry1 : Hw.LeafEntry := ⟨cpu1.asid, Hw.page va2, 3, leaf2⟩

/-- CPU 1 as it was made, with an empty cache: CPU 0's steps to `L13` leave it so. -/
def u0 : State :=
  State.fresh cpu1 len word old Hw.Cache.empty [] [some ((oldPool cpu1 old).zero 0)]
def t0 : State := { u0 with mem := word1 }
def t1 : State := switchAt t0
/-- CPU 1's first entry, which flushes the VM; CPU 0's EL0 runs on. -/
def t2 : State := enterAt t1
def t3 : State := { t2 with exitRun := false }
def t4 : State := fillAt t3 va2
def t5 : State := enterAt t4
def t6 : State := { t5 with cache := ⟨[entry1], []⟩ }

/-- The table descriptor `table_desc` builds for page `c` of CPU 1's pool. -/
def desc1 (c : Nat) : Word := Fence.poolTableDesc cpu1.poolIpa c

/-- What CPU 1's walk reads, and CPU 0's shadow for 0x40_1000: evaluated by compiled code. -/
theorem vals1 : Hw.read t5.shadow.image va2 0 (cpu1.root &&& Hw.ADDR) = some (desc1 1) ∧
    Hw.read t5.shadow.image va2 1 (desc1 1 &&& Hw.ADDR) = some (desc1 2) ∧
    Hw.read t5.shadow.image va2 2 (desc1 2 &&& Hw.ADDR) = some (desc1 3) ∧
    Hw.read t5.shadow.image va2 3 (desc1 3 &&& Hw.ADDR) = some leaf2 ∧
    Hw.isTable 0 (desc1 1) = true ∧ Hw.isTable 1 (desc1 2) = true ∧
    Hw.isTable 2 (desc1 3) = true ∧ entry1.usable cpu1.asid va2 = true ∧
    st13.shadow.leafOf (untag va2) = none ∧ ¬ OwesVm t3 := by
  native_decide

theorem ownT2 : Own cpu1 t1 t2 := enter_own t1 rfl rfl rfl (Or.inr rfl)
theorem ownT3 : Own cpu1 t2 t3 := .exit rfl
theorem ownT6 : Own cpu1 t5 t6 := by
  obtain ⟨h0, h1, h2, h3, i0, i1, i2, -⟩ := vals1
  exact .hwFill (.mk (newer := []) (older := []) (Shadow.PoolView.refl t5.shadow)
    (.leaf Hw.Cache.empty va2 0 _ 3 _ leaf2 (Hw.page va2) .refl bits.2.1 .root
      (.down 0 _ (desc1 1) 3 _ h0 i0 (.down 1 _ (desc1 2) 3 _ h1 i1
        (.down 2 _ (desc1 3) 3 _ h2 i2 (.here 3 _)))) h3 bits.2.2.2.2.2.2.1 rfl))

def B0 : Smp.State lane.n := L13.set c1 t0
def B1 : Smp.State lane.n := B0.set c1 t1
def B2 : Smp.State lane.n := B1.set c1 t2
def B3 : Smp.State lane.n := B2.set c1 t3
def B4 : Smp.State lane.n := B3.set c1 t4
def B5 : Smp.State lane.n := B4.set c1 t5
def B6 : Smp.State lane.n := B5.set c1 t6

theorem view1 : L13.view c1 = u0 := rfl
theorem laneB0 : Smp.Flushed lane B0 := .step lane13 (step_of view1 (.kernelWrite word1) rfl)
theorem laneB1 : Smp.Flushed lane B1 :=
  .step laneB0 (step_of (Smp.view_set_self _ _ rfl) (switch_own t0 ⟨rfl, Or.inl rfl⟩) rfl)
theorem laneB2 : Smp.Flushed lane B2 :=
  .step laneB1 (step_of (Smp.view_set_self _ _ rfl) ownT2 rfl)
theorem laneB3 : Smp.Flushed lane B3 :=
  .step laneB2 (step_of (Smp.view_set_self _ _ rfl) ownT3 rfl)
theorem laneB4 : Smp.Flushed lane B4 :=
  .step laneB3 (step_of (Smp.view_set_self _ _ rfl)
    (fill_own t3 va2 ⟨rfl, Or.inl rfl⟩ vals1.2.2.2.2.2.2.2.2.2 rfl fun h => absurd rfl h) rfl)
theorem laneB5 : Smp.Flushed lane B5 :=
  .step laneB4 (step_of (Smp.view_set_self _ _ rfl) (enter_own t4 rfl rfl rfl (Or.inr rfl)) rfl)
theorem laneB6 : Smp.Flushed lane B6 :=
  .step laneB5 (step_of (Smp.view_set_self _ _ rfl) ownT6 rfl)

/-- L3.e with both CPUs at EL0, CPU 0 on its ring vCPU and CPU 1 on its exit vCPU, and CPU 1's entry
for 0x40_1000 in the TLBs they share: CPU 1 translates the address with it, its own shadow's leaf;
CPU 0, whose shadow has no leaf for the address, translates it with nothing. -/
example : (B6.cpu c0).ring = .el0 ∧ (B6.cpu c1).exitRun = true ∧ entry1 ∈ B6.cache.leaves ∧
    (B6.cpu c1).shadow.leafOf (untag va2) = some leaf2 ∧
    ∀ d, ¬ Hw.Fetch B6.cache (B6.cpu c0).shadow.image cpu.root cpu.asid va2 d := by
  obtain ⟨-, -, -, -, -, -, -, hu, hnone, -⟩ := vals1
  refine ⟨rfl, rfl, List.mem_singleton_self _, ?_, fun d hf => ?_⟩
  · exact l3_no_stale lane laneB6.reach c1 (Or.inl rfl) (Shadow.PoolView.refl _)
      (Hw.Fetch.hit_eq entry1 bits.2.1 (List.mem_singleton_self _) hu bits.2.2.2.2.2.2.2.2.1)
  · have h := l3_no_stale lane laneB6.reach c0 (Or.inr rfl) (Shadow.PoolView.refl _) hf
    have h' : st13.shadow.leafOf (untag va2) = some d := h
    rw [hnone] at h'
    cases h'

end L3Example

end Wall
