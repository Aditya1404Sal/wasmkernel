-- SPDX-License-Identifier: MIT
-- Copyright (C) 2026 unkernel contributors

import Wall.Arm
import Wall.Fence
import Wall.Layer1
import Std.Tactic.BVDecide

/-!
Layer 2, the outer fence: stage 2 maps only the wasm memory and the host-only slots, with the
rights the design gives them; TTBR1 gives EL0 nothing; every descriptor TTBR0 can reach maps below
the host-only region or links a page of the CPU's own read-only pool; the TCR_EL1 and SCTLR_EL1
values the lane writes give the behaviour the claims assume; each CPU has its own ASID. The
registers the lane cannot write (TCR2_EL1, PIR_EL1, PIRE0_EL1, POR_EL1, POR_EL0, SCTLR2_EL1) are
assumed without effect, with effective TCR2_EL1 = 0 (see `tcrOk`).

What must hold for each of the 64 CPU counts is checked by evaluation (`native_decide`), the rest
by `omega` and `bv_decide`.
-/

namespace Wall

open Fence

/-- Two mappings that share no byte. -/
def Fence.Slot.apart (a b : Slot) : Prop :=
  a.ipa + a.len ≤ b.ipa ∨ b.ipa + b.len ≤ a.ipa

instance : DecidableRel Fence.Slot.apart := fun a b =>
  inferInstanceAs (Decidable (a.ipa + a.len ≤ b.ipa ∨ b.ipa + b.len ≤ a.ipa))

/-! L2.a Stage 2. -/

/-- Every slot of every layout of 1 to 64 CPUs: 16 KiB aligned, not empty, inside
`[HOST_IPA, IPA_LIMIT)`, and apart from every other slot. -/
theorem slots_checked : ∀ n, n < MAX_VCPUS →
    (∀ s ∈ slots (n + 1), s.ipa % UNIT = 0 ∧ s.len % UNIT = 0 ∧ 0 < s.len ∧
      HOST_IPA ≤ s.ipa ∧ s.ipa + s.len ≤ IPA_LIMIT) ∧
    (slots (n + 1)).Pairwise Slot.apart := by
  native_decide

/-- What each slot of any layout is: the stub (read and execute), the EL1 tables (read), a CPU's
data page (read and write) or a CPU's pool (read). -/
private theorem slot_kinds (cpus : Nat) : ∀ s ∈ slots cpus,
    (s = stubSlot ∧ s.flags = .rx) ∨
    (s = tablesSlot ∧ s.flags = .ro) ∨
    (∃ c < cpus, s = dataSlot c ∧ s.flags = .rw) ∨
    (∃ c < cpus, s = poolSlot cpus c ∧ s.flags = .ro) := by
  intro s hs
  simp only [slots, List.cons_append, List.nil_append, List.mem_cons, List.mem_append,
    List.mem_map, List.mem_range] at hs
  rcases hs with rfl | rfl | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨c, hc, rfl, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨c, hc, rfl, rfl⟩))

/-- Every slot of any layout starts at or above the host-only region. -/
private theorem slot_above_host (cpus : Nat) : ∀ s ∈ slots cpus, HOST_IPA ≤ s.ipa := by
  intro s hs
  rcases slot_kinds cpus s hs with
    ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨c, _, rfl, _⟩ | ⟨c, _, rfl, _⟩ <;>
    simp only [stubSlot, tablesSlot, dataSlot, poolSlot] <;> omega

/-- L2.a Stage 2, the map. For 1 to 64 CPUs and a wasm memory the lane accepts (`memoryOk`:
a whole number of 16 KiB units, at most 4 GiB): every mapping stage 2 makes is 16 KiB aligned and
not empty; the host-only slots start at or above 2^32 and end at or below 2^36; and no two mappings
share a byte, the memory `[0, len)` included. -/
theorem l2_stage2_disjoint (len cpus : Nat) (hcpus : 1 ≤ cpus ∧ cpus ≤ MAX_VCPUS)
    (hlen : memoryOk len) :
    (∀ s ∈ stage2 len cpus, s.ipa % UNIT = 0 ∧ s.len % UNIT = 0 ∧ 0 < s.len) ∧
    (∀ s ∈ slots cpus, HOST_IPA ≤ s.ipa ∧ s.ipa + s.len ≤ IPA_LIMIT) ∧
    (stage2 len cpus).Pairwise Slot.apart := by
  obtain ⟨n, rfl⟩ : ∃ n, cpus = n + 1 := ⟨cpus - 1, by omega⟩
  obtain ⟨hs, hp⟩ := slots_checked n (by omega)
  refine ⟨?_, fun s h => ⟨(hs s h).2.2.2.1, (hs s h).2.2.2.2⟩, ?_⟩
  · intro s h
    simp only [stage2, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨by simp [UNIT], hlen.2.2, hlen.1⟩
    · exact ⟨(hs s h).1, (hs s h).2.1, (hs s h).2.2.1⟩
  · simp only [stage2, List.pairwise_cons]
    refine ⟨fun s h => Or.inl ?_, hp⟩
    have := (hs s h).2.2.2.1
    simp only [Nat.zero_add]
    omega

/-! The hypotheses of the layer-2 theorems hold for 4 CPUs and a memory of 512 MiB (the
sandbox's default). -/

example : (stage2 0x2000_0000 4).Pairwise Slot.apart :=
  (l2_stage2_disjoint 0x2000_0000 4 (by decide) (by decide)).2.2

/-- L2.a Stage 2, the rights. Stage 2 maps exactly the wasm memory, readable, writable and
executable, and the host-only slots; each slot is the stub (read and execute), the EL1 tables
(read only), a CPU's data page (read and write) or a CPU's shadow pool (read only). So nothing in
the host-only region is both writable and executable, and every page that holds translation tables
is read-only. -/
theorem l2_stage2_rights (len cpus : Nat) :
    stage2 len cpus = ⟨0, len, .rwx⟩ :: slots cpus ∧
    ∀ s ∈ slots cpus,
      (s = stubSlot ∧ s.flags = .rx) ∨
      (s = tablesSlot ∧ s.flags = .ro) ∨
      (∃ c < cpus, s = dataSlot c ∧ s.flags = .rw) ∨
      (∃ c < cpus, s = poolSlot cpus c ∧ s.flags = .ro) :=
  ⟨rfl, slot_kinds cpus⟩

example : stage2 0x2000_0000 4 = ⟨0, 0x2000_0000, .rwx⟩ :: slots 4 :=
  (l2_stage2_rights 0x2000_0000 4).1

/-! L2.b TTBR1. -/

/-- What `l2_ttbr1_no_el0` says of one stored (IPA, word) pair. -/
private def el1WordOk (p : Nat × Word) : Prop :=
  tablesSlot.ipa ≤ p.1 ∧ p.1 + 8 ≤ tablesSlot.ipa + 4 * PAGE ∧ p.1 % 8 = 0 ∧
    (p.1 < tablesSlot.ipa + 3 * PAGE →
      p.2 &&& DESC = DESC ∧ p.2 >>> 59 = 0b00110 ∧ Arm.el0Table p.2 = true ∧
      tablesSlot.ipa + PAGE ≤ (p.2 &&& Lane.OA).toNat ∧
      (p.2 &&& Lane.OA).toNat < tablesSlot.ipa + 4 * PAGE) ∧
    (tablesSlot.ipa + 3 * PAGE ≤ p.1 →
      p.2 &&& AP1 = 0 ∧ p.2 &&& Lane.UXN = Lane.UXN ∧
      Arm.el0Page p.2 = ⟨false, false, false⟩)

private instance : DecidablePred el1WordOk := fun p => by unfold el1WordOk; infer_instance

/-- The TTBR1 words for every layout of 1 to 64 CPUs and every stub of up to four pages. -/
theorem el1_checked : ∀ n, n < MAX_VCPUS → ∀ k, k < 5 →
    ∀ p ∈ el1TableWords (n + 1) k, el1WordOk p := by
  native_decide

/-- L2.b TTBR1. For 1 to 64 CPUs and a stub of up to four pages (its slot holds four), every word
the lane stores for TTBR1 lies, 8-aligned, inside the four table pages of the tables slot. Each
word of the first three pages (levels 0 to 2) is a table descriptor with APTable = 01 and UXNTable
= 1 and nothing else in bits 59 to 63, linking page 1, 2 or 3 of the same slot; each word of the
last page (level 3) is a leaf with AP[1] = 0 and UXN = 1, so `Arm.el0Page` gives EL0 no right.

TTBR1 is the slot's first page (`l2_ttbr_roots`). By Arm's hierarchical permissions
(TCR_EL1.HPD1 = 0, `l2_registers`), every TTBR1 walk passes a level-0 entry, which is zero (the
slot is new, zeroed memory) or one of these table descriptors, so EL0 has no access to any TTBR1
address. With FEAT_E0PD the lane also sets TCR_EL1.E0PD1, and the CPU refuses EL0's TTBR1
accesses before any walk. -/
theorem l2_ttbr1_no_el0 (cpus stubPages : Nat) (hcpus : 1 ≤ cpus ∧ cpus ≤ MAX_VCPUS)
    (hstub : stubPages ≤ 4) :
    ∀ p ∈ el1TableWords cpus stubPages,
      tablesSlot.ipa ≤ p.1 ∧ p.1 + 8 ≤ tablesSlot.ipa + 4 * PAGE ∧ p.1 % 8 = 0 ∧
      (p.1 < tablesSlot.ipa + 3 * PAGE →
        p.2 &&& DESC = DESC ∧ p.2 >>> 59 = 0b00110 ∧ Arm.el0Table p.2 = true ∧
        tablesSlot.ipa + PAGE ≤ (p.2 &&& Lane.OA).toNat ∧
        (p.2 &&& Lane.OA).toNat < tablesSlot.ipa + 4 * PAGE) ∧
      (tablesSlot.ipa + 3 * PAGE ≤ p.1 →
        p.2 &&& AP1 = 0 ∧ p.2 &&& Lane.UXN = Lane.UXN ∧
        Arm.el0Page p.2 = ⟨false, false, false⟩) := by
  obtain ⟨n, rfl⟩ : ∃ n, cpus = n + 1 := ⟨cpus - 1, by omega⟩
  exact el1_checked n (by omega) stubPages (by omega)

/-- With a one-page stub, the fourth stored word is the stub page's leaf, in the level-3 table. -/
example : Arm.el0Page ((el1TableWords 4 1)[3]'(by decide)).2 = ⟨false, false, false⟩ :=
  ((l2_ttbr1_no_el0 4 1 (by decide) (by decide) _ (List.getElem_mem (by decide))).2.2.2.2
    (by decide)).2.2

/-! L2.c TTBR0. -/

/-- Page `k` below 2^36 as a 64-bit address: `K * 4096` for a word `K` that is `k`. -/
private theorem page_word (k : Nat) (hk : k < 2 ^ 36) :
    ∃ K : Word, BitVec.ofNat 64 (k * 4096) = K * 4096 ∧ K.toNat = k ∧ K < 0x10_0000_0000 ∧
      (K * 4096).toNat = k * 4096 := by
  have hnat : (BitVec.ofNat 64 k).toNat = k := by
    rw [BitVec.toNat_ofNat]
    omega
  refine ⟨BitVec.ofNat 64 k, by rw [BitVec.ofNat_mul]; rfl, hnat, ?_, ?_⟩
  · rw [BitVec.lt_def, hnat]
    exact hk
  · have h4096 : (4096 : Word).toNat = 4096 := rfl
    rw [BitVec.toNat_mul, h4096, hnat]
    omega

/-- A 4 KiB-aligned IPA below 2^48 with the type bits: a table descriptor whose output address is
that IPA. -/
theorem table_desc_oa (k : Nat) (hk : k < 2 ^ 36) :
    (BitVec.ofNat 64 (k * 4096) ||| Lane.TYPE) &&& DESC = DESC ∧
    ((BitVec.ofNat 64 (k * 4096) ||| Lane.TYPE) &&& Lane.OA).toNat = k * 4096 := by
  obtain ⟨K, hK, -, hlt, hmul⟩ := page_word k hk
  rw [hK]
  have hoa : (K * 4096 ||| Lane.TYPE) &&& Lane.OA = K * 4096 := by
    simp only [Lane.TYPE, Lane.OA]
    bv_decide
  refine ⟨by simp only [Lane.TYPE, DESC]; bv_decide, ?_⟩
  rw [hoa, hmul]

/-- The roots of the two walks. TTBR0 of CPU `c` (`ttbr0` in vcpu.rs) has the first page of CPU
`c`'s pool as its base address, bits 11 to 0 clear (CnP among them), and the CPU's ASID in bits 63
to 48. TTBR1 (`fixed_registers` in vm.rs) has the first page of the tables slot as its base
address, and bits 11 to 0 and 63 to 48 clear. `fence.txt` ties `ttbr0` and `ttbr1` to the code:
the TTBR0 of every CPU of every layout, and the TTBR0_EL1 and TTBR1_EL1 entries of the register
list `Vm::registers` sets. -/
theorem l2_ttbr_roots (cpus c : Nat) (hcpus : cpus ≤ MAX_VCPUS) (hc : c < cpus) :
    (ttbr0 cpus c &&& Lane.OA).toNat = (poolSlot cpus c).ipa ∧ ttbr0 cpus c &&& 0xfff = 0 ∧
    (ttbr0 cpus c >>> 48).toNat = asid c ∧
    (ttbr1 &&& Lane.OA).toNat = tablesSlot.ipa ∧ ttbr1 &&& 0xfff = 0 ∧ ttbr1 >>> 48 = 0 := by
  simp only [MAX_VCPUS] at hcpus
  obtain ⟨k, hk⟩ : ∃ k, k = 2 ^ 20 + (2 + cpus) * 4 + c * 8192 := ⟨_, rfl⟩
  have hipa : (poolSlot cpus c).ipa = k * 4096 := by
    simp only [poolSlot, HOST_IPA, UNIT, POOL_LEN]
    omega
  obtain ⟨K, hK, -, hlt, hmul⟩ := page_word k (by omega)
  have hA : (BitVec.ofNat 64 (asid c)).toNat = asid c := by
    rw [BitVec.toNat_ofNat]
    simp only [asid]
    omega
  have hAlt : BitVec.ofNat 64 (asid c) < 0x1_0000 := by
    have h : (0x1_0000 : Word).toNat = 0x1_0000 := rfl
    rw [BitVec.lt_def, hA, h]
    simp only [asid]
    omega
  simp only [ttbr0, hipa, hK]
  generalize BitVec.ofNat 64 (asid c) = A at hA hAlt
  have hbits : (K * (4096 : Word) ||| A <<< 48) &&& Lane.OA = K * 4096 ∧
      (K * (4096 : Word) ||| A <<< 48) &&& (0xfff : Word) = 0 ∧
      (K * (4096 : Word) ||| A <<< 48) >>> 48 = A := by
    simp only [Lane.OA]
    bv_decide
  obtain ⟨h1, h2, h3⟩ := hbits
  refine ⟨by rw [h1, hmul], h2, by rw [h3, hA], by decide, by decide, by decide⟩

example : (ttbr0 4 2 >>> 48).toNat = asid 2 :=
  (l2_ttbr_roots 4 2 (by decide) (by decide)).2.2.1

/-- L2.c TTBR0. TTBR0 is the CPU's shadow root, the first page of its own pool
(`l2_ttbr_roots`), and every descriptor the shadow holds is a leaf `leaf_attr` built or a table
descriptor `table_desc` built.

1. A leaf: whenever `leaf_attr` gives a descriptor for a kernel PTE and a memory of at most 4 GiB
   (`check_memory`), its page ends at or below 2^32 (`l1_below_host`), so below every slot of the
   host-only region, whatever the CPU count.
2. A table descriptor: for 1 to 64 CPUs, CPU `c`'s pool at its slot's IPA, and every page of a
   32 MiB pool, `poolTableDesc` has the type bits of a table descriptor and links a page that lies
   wholly inside CPU `c`'s own pool slot, which stage 2 maps read-only (`l2_stage2_rights`).

So the walker never leaves the pool through a table descriptor, and EL0 reaches only
`[0, len)`. -/
theorem l2_ttbr0_inside :
    (∀ (len e d : Word) (cpus : Nat), len ≤ 0x1_0000_0000 →
      Lane.leafAttr (Lane.kernelLeaf len e) = some d →
      (d &&& Lane.OA).toNat + PAGE ≤ HOST_IPA ∧
      ∀ s ∈ slots cpus, (d &&& Lane.OA).toNat + PAGE ≤ s.ipa) ∧
    (∀ cpus c page, cpus ≤ MAX_VCPUS → c < cpus → page < POOL_LEN / PAGE →
      poolTableDesc (BitVec.ofNat 64 (poolSlot cpus c).ipa) page &&& DESC = DESC ∧
      (poolSlot cpus c).ipa ≤
        (poolTableDesc (BitVec.ofNat 64 (poolSlot cpus c).ipa) page &&& Lane.OA).toNat ∧
      (poolTableDesc (BitVec.ofNat 64 (poolSlot cpus c).ipa) page &&& Lane.OA).toNat + PAGE ≤
        (poolSlot cpus c).ipa + (poolSlot cpus c).len) := by
  refine ⟨fun len e d cpus hlen hd => ?_, fun cpus c page hcpus hc hpage => ?_⟩
  · have hb := l1_below_host len e d hlen hd
    generalize d &&& Lane.OA = x at hb ⊢
    rw [BitVec.le_def, BitVec.toNat_add, BitVec.toNat_setWidth] at hb
    have hlt := x.isLt
    simp at hb
    have hd' : x.toNat + PAGE ≤ HOST_IPA := by
      simp only [PAGE, HOST_IPA]
      omega
    exact ⟨hd', fun s hs => Nat.le_trans hd' (slot_above_host cpus s hs)⟩
  · simp only [POOL_LEN, PAGE, MAX_VCPUS] at hpage hcpus
    obtain ⟨k, hk⟩ : ∃ k, k = 2 ^ 20 + (2 + cpus) * 4 + c * 8192 + page := ⟨_, rfl⟩
    have hipa : (poolSlot cpus c).ipa + page * 4096 = k * 4096 := by
      simp only [poolSlot, HOST_IPA, UNIT, POOL_LEN]
      omega
    have hdesc : poolTableDesc (BitVec.ofNat 64 (poolSlot cpus c).ipa) page =
        BitVec.ofNat 64 (k * 4096) ||| Lane.TYPE := by
      rw [poolTableDesc, ← hipa, BitVec.ofNat_add, BitVec.ofNat_mul]
      rfl
    obtain ⟨hty, hoa⟩ := table_desc_oa k (by omega)
    rw [hdesc, hoa]
    refine ⟨hty, ?_, ?_⟩ <;> simp only [poolSlot, HOST_IPA, UNIT, POOL_LEN, PAGE] <;> omega

/-- The leaf of layer 1's examples (PTE `0x4d7` in 64 KiB), and page 5 of CPU 2's pool. -/
example : ((0x0060_0000_0000_1f43 : Word) &&& Lane.OA).toNat + PAGE ≤ HOST_IPA ∧
    (poolTableDesc (BitVec.ofNat 64 (poolSlot 4 2).ipa) 5 &&& Lane.OA).toNat + PAGE ≤
      (poolSlot 4 2).ipa + (poolSlot 4 2).len :=
  ⟨(l2_ttbr0_inside.1 0x10000 0x4d7 0x0060_0000_0000_1f43 4 (by decide) (by decide)).1,
    (l2_ttbr0_inside.2 4 2 5 (by decide) (by decide) (by decide)).2.2⟩

/-! L2.d Registers. -/

/-- L2.d Registers. For every combination of the host features the probe reads, the TCR_EL1 and
SCTLR_EL1 values the lane writes have every bit the claims depend on (`tcrOk`, `sctlrOk`, whose
comments give each bit and why). -/
theorem l2_registers : ∀ f, tcrOk f (tcr f) = true ∧ sctlrOk (sctlr f) = true := by
  intro ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- A host with every feature the probe reads. -/
example : tcrOk ⟨true, true, true, true⟩ (tcr ⟨true, true, true, true⟩) = true :=
  (l2_registers ⟨true, true, true, true⟩).1

/-! L2.e ASIDs. -/

/-- L2.e ASIDs. Each vCPU of CPU `i`, the exit vCPU and the ring vCPU, runs with ASID `i + 1`
(`asid i`, the ASID field of the TTBR0 both use, `l2_ttbr_roots`): for up to 64 CPUs it is never 0
and below 256 (it fits an 8-bit ASID, whatever TCR_EL1.AS), and two vCPUs share an ASID exactly when
they are the two vCPUs of one CPU. -/
theorem l2_asids (cpus : Nat) (hcpus : cpus ≤ MAX_VCPUS) :
    ∀ i < cpus, ∀ j < cpus, ∀ v w : Vcpu,
      (vcpuTtbr0 cpus i v >>> 48).toNat = asid i ∧ asid i ≠ 0 ∧ asid i < 256 ∧
      (vcpuTtbr0 cpus i v >>> 48 = vcpuTtbr0 cpus j w >>> 48 ↔ i = j) := by
  intro i hi j hj v w
  have hai := (l2_ttbr_roots cpus i hcpus hi).2.2.1
  have haj := (l2_ttbr_roots cpus j hcpus hj).2.2.1
  refine ⟨hai, by simp [asid], by simp only [asid, MAX_VCPUS] at *; omega, ?_⟩
  constructor
  · intro h
    have h2 := congrArg BitVec.toNat h
    simp only [vcpuTtbr0] at h2
    rw [hai, haj] at h2
    simp only [asid] at h2
    omega
  · rintro rfl
    rfl

example : vcpuTtbr0 64 63 .ring >>> 48 ≠ vcpuTtbr0 64 0 .exit >>> 48 := fun h =>
  absurd ((l2_asids 64 (by decide) 63 (by decide) 0 (by decide) .ring .exit).2.2.2.mp h)
    (by decide)

example : vcpuTtbr0 64 5 .ring >>> 48 = vcpuTtbr0 64 5 .exit >>> 48 :=
  (l2_asids 64 (by decide) 5 (by decide) 5 (by decide) .ring .exit).2.2.2.mpr rfl

end Wall
