-- SPDX-License-Identifier: MIT
-- Copyright (C) 2026 unkernel contributors

import Wall.Arm
import Wall.Lane
import Std.Tactic.BVDecide

/-!
Layer 1, one translation: the shadow leaf the lane builds from one kernel PTE never lets EL0 do more
than kwemu would, maps the kernel's page inside the memory, and has the shadow's fixed shape; the
lane's walk finds the entry kwemu's walk ends on and reads only words inside the memory.

The single-word theorems hold for every 64-bit PTE and memory length (`bv_decide`); address bounds
are stated on 65-bit zero-extensions, so no wrap hides a case.
-/

namespace Wall

/-! Proof helpers. -/

private theorem checkedAdd_any (a b : Word) (p : Word → Bool) :
    (Lane.checkedAdd a b).any p = (!(a + b < a) && p (a + b)) := by
  unfold Lane.checkedAdd
  split <;> simp_all

/-- Unfolds every bit constant of the three models, for `bv_decide`. -/
local macro "unfold_bits" : tactic => `(tactic| simp only [Arm.el0Page, Arm.Rights.allows,
  Kwemu.allows, Kwemu.pa, Kwemu.ppnMask, Kwemu.V, Kwemu.R, Kwemu.W, Kwemu.X, Kwemu.U, Kwemu.A,
  Kwemu.D, Lane.ptePa, Lane.OA, Lane.LEAF, Lane.AP, Lane.AP_EL0_RW, Lane.AP_EL0_RO,
  Lane.AP_EL1_ONLY, Lane.UXN, Lane.TYPE, Lane.ATTR_NORMAL, Lane.SH_INNER, Lane.AF, Lane.NG,
  Lane.PXN, Lane.PAGE, Lane.Pte.V, Lane.Pte.R, Lane.Pte.W, Lane.Pte.X, Lane.Pte.U, Lane.Pte.A,
  Lane.Pte.D, Lane.Pte.PPN_MASK] at *)

/-- Splits `leafAttr (kernelLeaf len e) = some d` into the two tests that passed and `d`'s value. -/
local macro "open_leaf" hd:ident : tactic => `(tactic| (
  simp only [Lane.kernelLeaf, checkedAdd_any] at $hd:ident
  split at $hd:ident
  all_goals simp only [Lane.leafAttr, reduceCtorEq] at $hd:ident
  split at $hd:ident
  all_goals simp only [reduceCtorEq, Option.some.injEq] at $hd:ident
  subst $hd:ident))

/-! L1.a to L1.c and L1.e: one PTE. -/

/-- L1.a Rights. Whatever EL0 may do through the shadow leaf of PTE `e`, by Arm's rules, kwemu lets
`e` do: `e` is valid, and read needs R, U, A; write needs W, U, A, D; exec needs X, U, A; W without
R is refused. -/
theorem l1_rights (len e d : Word) (a : Access)
    (hd : Lane.leafAttr (Lane.kernelLeaf len e) = some d)
    (harm : (Arm.el0Page d).allows a = true) :
    e &&& Kwemu.V = Kwemu.V ∧ Kwemu.allows e a = true := by
  open_leaf hd
  cases a <;> unfold_bits <;> bv_decide

/-! The hypotheses hold for a user data page: PTE `0x4d7` (page 1 with V R W U A D) in a memory of
64 KiB gives the shadow leaf `0x0060_0000_0000_1f43` (page 1, EL0 read-write, UXN), through which
Arm lets EL0 write. Each example below applies one theorem to that case. -/

example : Kwemu.allows 0x4d7 .write = true :=
  (l1_rights 0x10000 0x4d7 0x0060_0000_0000_1f43 .write (by decide) (by decide)).2

/-- L1.b Inside. The shadow leaf maps the page `e` points at, and that page lies wholly inside the
memory of `len` bytes. -/
theorem l1_inside (len e d : Word) (hd : Lane.leafAttr (Lane.kernelLeaf len e) = some d) :
    d &&& Lane.OA = Kwemu.pa e ∧ (d &&& Lane.OA).setWidth 65 + 4096 ≤ len.setWidth 65 := by
  open_leaf hd
  unfold_bits
  bv_decide

example : (0x0060_0000_0000_1f43 : Word) &&& Lane.OA = Kwemu.pa 0x4d7 :=
  (l1_inside 0x10000 0x4d7 0x0060_0000_0000_1f43 (by decide)).1

/-- L1.b Below the host. With the memory at most 4 GiB (`check_memory`), the page lies below the
host-only region at IPA 2^32. -/
theorem l1_below_host (len e d : Word) (hlen : len ≤ 0x1_0000_0000)
    (hd : Lane.leafAttr (Lane.kernelLeaf len e) = some d) :
    (d &&& Lane.OA).setWidth 65 + 4096 ≤ 0x1_0000_0000 := by
  have := (l1_inside len e d hd).2
  bv_decide

example : ((0x0060_0000_0000_1f43 : Word) &&& Lane.OA).setWidth 65 + 4096 ≤ 0x1_0000_0000 :=
  l1_below_host 0x10000 0x4d7 0x0060_0000_0000_1f43 (by decide) (by decide)

/-- L1.c Shape. Apart from its output address, AP and UXN, the shadow leaf is exactly `LEAF`: a
valid 4 KiB page descriptor with AttrIndx 0, inner shareable, AF, nG and PXN, and no other bit (no
contiguous bit, no DBM, no software bits). -/
theorem l1_shape (len e d : Word) (hd : Lane.leafAttr (Lane.kernelLeaf len e) = some d) :
    d &&& ~~~(Lane.OA ||| Lane.AP ||| Lane.UXN) = Lane.LEAF := by
  open_leaf hd
  unfold_bits
  bv_decide

example : (0x0060_0000_0000_1f43 : Word) &&& ~~~(Lane.OA ||| Lane.AP ||| Lane.UXN) = Lane.LEAF :=
  l1_shape 0x10000 0x4d7 0x0060_0000_0000_1f43 (by decide)

/-- L1.e Progress. If kwemu allows an access through a valid PTE whose page lies inside a memory of
at most 4 GiB, the lane's fill maps it: `leaf_attr` gives a leaf, `Walk::allows` passes, and the CPU
allows the access through that leaf. -/
theorem l1_progress (len e : Word) (a : Access) (hlen : len ≤ 0x1_0000_0000)
    (hv : e &&& Kwemu.V = Kwemu.V) (hin : (Kwemu.pa e).setWidth 65 + 4096 ≤ len.setWidth 65)
    (hk : Kwemu.allows e a = true) :
    ∃ d, Lane.leafAttr (Lane.kernelLeaf len e) = some d ∧
      (Lane.kernelLeaf len e).allows a = true ∧ (Arm.el0Page d).allows a = true := by
  simp only [Lane.kernelLeaf, checkedAdd_any]
  split
  · simp only [Lane.leafAttr]
    split
    · exfalso
      cases a <;> unfold_bits <;> bv_decide
    · refine ⟨_, rfl, ?_, ?_⟩ <;> cases a <;> simp only [Lane.Walk.allows, Arm.Rights.allows] <;>
        unfold_bits <;> bv_decide
  · exfalso
    cases a <;> unfold_bits <;> bv_decide

example : ∃ d, Lane.leafAttr (Lane.kernelLeaf 0x10000 0x4d7) = some d :=
  (l1_progress 0x10000 0x4d7 .write (by decide) (by decide) (by decide) (by decide)).imp
    fun _ h => h.1

/-- Check mode's judge is sound: if `judge d w` holds, every EL0 right Arm gives through `d` is one
`w` allows, and `d` maps `w`'s page. -/
theorem l1_judge_sound (d : Word) (w : Lane.Walk) (a : Access)
    (hj : Lane.judge d w = true) (harm : (Arm.el0Page d).allows a = true) :
    w.allows a = true ∧ ∀ pa r wr x dd, w = .leaf pa r wr x dd → d &&& Lane.OA = pa := by
  cases w with
  | leaf pa r wr x dd =>
    simp only [Lane.judge] at hj
    refine ⟨?_, fun pa' r' wr' x' dd' h => ?_⟩
    · cases a <;> simp only [Lane.Walk.allows] at * <;> unfold_bits <;> bv_decide
    · cases h
      cases a <;> simp only [Lane.Walk.allows] at * <;> unfold_bits <;> bv_decide
  | fault =>
    simp only [Lane.judge] at hj
    exfalso
    cases a <;> unfold_bits <;> bv_decide

example : (Lane.kernelLeaf 0x10000 0x4d7).allows .write = true :=
  (l1_judge_sound 0x0060_0000_0000_1f43 (Lane.kernelLeaf 0x10000 0x4d7) .write (by decide)
    (by decide)).1

/-! L1.d: the four-level walk. -/

theorem index_le (va : Word) (l : Nat) : Lane.index va l ≤ 511 := by
  unfold Lane.index
  generalize va >>> (12 + 9 * l) = x
  bv_decide

/-- `checked_add` of an 8-aligned table and an index that does not wrap: the 8-aligned entry. -/
theorem entry_addr (table i : Word) (hi : i ≤ 511) (ha : table &&& 7 = 0)
    (hw : table.setWidth 65 + i.setWidth 65 * 8 < 0x1_0000_0000_0000_0000) :
    Lane.checkedAdd table (i * 8) = some (table + i * 8) ∧ (table + i * 8) &&& 7 = 0 := by
  have h1 : ¬(table + i * 8 < table) := by bv_decide
  exact ⟨by unfold Lane.checkedAdd; rw [ite_eq_right h1], by bv_decide⟩

/-- A table a PTE points at is 4 KiB-aligned and below 2^56, so its entries never wrap. -/
theorem pte_table (e i : Word) (hi : i ≤ 511) :
    Lane.ptePa e &&& 7 = 0 ∧
      (Lane.ptePa e).setWidth 65 + i.setWidth 65 * 8 < 0x1_0000_0000_0000_0000 := by
  unfold_bits
  constructor <;> bv_decide

/-- Where kwemu's walk ends when it reads last-level entry `e`. -/
private def kwEnd (e : Word) : Kwemu.Walk :=
  if e &&& Kwemu.V != 0 && e &&& (Kwemu.R ||| Kwemu.W ||| Kwemu.X) != 0 then .leaf e else .fault

private theorem leafEntryFrom_zero (mem : Word → Option Word) (va table : Word) :
    Lane.leafEntryFrom mem va 0 table =
      (Lane.checkedAdd table (Lane.index va 0 * 8)).bind fun a =>
        (Lane.load mem a).bind fun e => some (table, e) := rfl

/-- The lane's test above the last level, with kwemu's names for the same bits. -/
private theorem leafEntryFrom_succ (mem : Word → Option Word) (va table : Word) (l : Nat) :
    Lane.leafEntryFrom mem va (l + 1) table =
      (Lane.checkedAdd table (Lane.index va (l + 1) * 8)).bind fun a =>
        (Lane.load mem a).bind fun e =>
          if (e &&& Kwemu.V == 0 || e &&& (Kwemu.R ||| Kwemu.W ||| Kwemu.X) != 0) = true then none
          else Lane.leafEntryFrom mem va l (Kwemu.pa e) := rfl

private theorem walkFrom_eq (mem : Word → Option Word) (va table : Word) (l : Nat) :
    Kwemu.walkFrom mem va l table =
      match mem (table + Lane.index va l * 8) with
      | none => .trap
      | some e =>
        if e &&& Kwemu.V == 0 then .fault
        else if e &&& (Kwemu.R ||| Kwemu.W ||| Kwemu.X) != 0 then
          if l != 0 then .fault else .leaf e
        else
          match l with
          | 0 => .fault
          | l + 1 => Kwemu.walkFrom mem va l (Kwemu.pa e) := by
  rw [Kwemu.walkFrom]
  rfl

/-- kwemu's last level once it has read entry `e`, with `v` for "V is clear" and `x` for "R, W or X
is set". -/
private theorem last_level (v x : Bool) (e : Word) :
    (if v = true then Kwemu.Walk.fault
      else if x = true then (if (0 : Nat) != 0 then .fault else .leaf e) else .fault) =
    if (!v && x) = true then .leaf e else .fault := by
  cases v <;> cases x <;> rfl

/-- kwemu above the last level once it has read entry `e`: it goes on to `k` or faults. -/
private theorem upper_level (v x : Bool) (e : Word) (l : Nat) (k : Kwemu.Walk) :
    (if v = true then Kwemu.Walk.fault
      else if x = true then (if l + 1 != 0 then .fault else .leaf e) else k) =
    if (v || x) = true then .fault else k := by
  cases v <;> cases x <;> simp

private theorem load_some {mem : Word → Option Word} {a e : Word} (h : Lane.load mem a = some e) :
    mem a = some e := by
  unfold Lane.load at h
  split at h
  · exact h
  · contradiction

private theorem load_aligned (mem : Word → Option Word) {a : Word} (h : a &&& 7 = 0) :
    Lane.load mem a = mem a := by
  unfold Lane.load
  rw [ite_eq_left (beq_iff_eq.mpr h)]

private theorem checkedAdd_some {a b c : Word} (h : Lane.checkedAdd a b = some c) : c = a + b := by
  unfold Lane.checkedAdd at h
  split at h
  · contradiction
  · injection h with h
    exact h.symm

/-- Whatever entry the lane's walk finds from `table` at `level`, kwemu's walk from there ends on it. -/
private theorem safe_from (mem : Word → Option Word) (va : Word) :
    ∀ (l : Nat) (table t e : Word), Lane.leafEntryFrom mem va l table = some (t, e) →
      Kwemu.walkFrom mem va l table = kwEnd e := by
  intro l
  induction l with
  | zero =>
    intro table t e h
    rw [leafEntryFrom_zero] at h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e', he, h⟩ := Option.bind_eq_some_iff.mp h
    have he' : e' = e := congrArg Prod.snd (Option.some.inj h)
    subst he'
    rw [walkFrom_eq, ← checkedAdd_some ha, load_some he]
    exact last_level (e' &&& Kwemu.V == 0) (e' &&& (Kwemu.R ||| Kwemu.W ||| Kwemu.X) != 0) e'
  | succ l ih =>
    intro table t e h
    rw [leafEntryFrom_succ] at h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e', he, h⟩ := Option.bind_eq_some_iff.mp h
    rw [walkFrom_eq, ← checkedAdd_some ha, load_some he]
    show (if e' &&& Kwemu.V == 0 then Kwemu.Walk.fault
      else if e' &&& (Kwemu.R ||| Kwemu.W ||| Kwemu.X) != 0 then
        if l + 1 != 0 then .fault else .leaf e'
      else Kwemu.walkFrom mem va l (Kwemu.pa e')) = kwEnd e
    rw [upper_level]
    split at h
    · contradiction
    · rename_i hc
      rw [ite_eq_right hc]
      exact ih (Kwemu.pa e') t e h

/-- From a table whose entry address is 8-aligned and does not wrap, a leaf kwemu's walk ends on is
an entry the lane's walk finds. -/
private theorem agree_from (mem : Word → Option Word) (va : Word) :
    ∀ (l : Nat) (table e : Word), table &&& 7 = 0 →
      table.setWidth 65 + (Lane.index va l).setWidth 65 * 8 < 0x1_0000_0000_0000_0000 →
      Kwemu.walkFrom mem va l table = .leaf e →
      ∃ t, Lane.leafEntryFrom mem va l table = some (t, e) := by
  intro l
  induction l with
  | zero =>
    intro table e ha hw h
    obtain ⟨hadd, hal⟩ := entry_addr table _ (index_le va 0) ha hw
    rw [walkFrom_eq] at h
    rw [leafEntryFrom_zero, hadd, Option.bind_some, load_aligned mem hal]
    cases hm : mem (table + Lane.index va 0 * 8) with
    | none =>
      rw [hm] at h
      cases h
    | some e' =>
      rw [hm] at h
      have h' : kwEnd e' = .leaf e :=
        (last_level (e' &&& Kwemu.V == 0) (e' &&& (Kwemu.R ||| Kwemu.W ||| Kwemu.X) != 0) e').symm.trans h
      unfold kwEnd at h'
      split at h'
      · cases h'
        exact ⟨table, rfl⟩
      · cases h'
  | succ l ih =>
    intro table e ha hw h
    obtain ⟨hadd, hal⟩ := entry_addr table _ (index_le va (l + 1)) ha hw
    rw [walkFrom_eq] at h
    rw [leafEntryFrom_succ, hadd, Option.bind_some, load_aligned mem hal]
    cases hm : mem (table + Lane.index va (l + 1) * 8) with
    | none =>
      rw [hm] at h
      cases h
    | some e' =>
      rw [hm] at h
      have h' := (upper_level (e' &&& Kwemu.V == 0) (e' &&& (Kwemu.R ||| Kwemu.W ||| Kwemu.X) != 0)
        e' l (Kwemu.walkFrom mem va l (Kwemu.pa e'))).symm.trans h
      rw [Option.bind_some]
      split at h'
      · cases h'
      · rename_i hc
        rw [ite_eq_right hc]
        obtain ⟨pa, hpa⟩ := pte_table e' (Lane.index va l) (index_le va l)
        exact ih (Kwemu.pa e') e pa hpa h'

private theorem frame_from (len : Word) (word word' : Word → Word)
    (hw : ∀ a, a &&& 7 = 0 → a.toNat + 8 ≤ len.toNat → word' a = word a) (va : Word) :
    ∀ (l : Nat) (table : Word),
      Lane.leafEntryFrom (memOf len word') va l table =
        Lane.leafEntryFrom (memOf len word) va l table := by
  have hload : Lane.load (memOf len word') = Lane.load (memOf len word) := by
    funext a
    unfold Lane.load memOf
    by_cases h7 : (a &&& 7 == 0) = true
    · by_cases hin : a.toNat + 8 ≤ len.toNat
      · rw [ite_eq_left h7, ite_eq_left h7, ite_eq_left hin, ite_eq_left hin, hw a (beq_iff_eq.mp h7) hin]
      · rw [ite_eq_left h7, ite_eq_left h7, ite_eq_right hin, ite_eq_right hin]
    · rw [ite_eq_right h7, ite_eq_right h7]
  intro l
  induction l with
  | zero => intro table; rw [leafEntryFrom_zero, leafEntryFrom_zero, hload]
  | succ l ih =>
    intro table
    rw [leafEntryFrom_succ, leafEntryFrom_succ, hload]
    simp only [ih]

theorem kernelLeaf_of_kwEnd (len e : Word) (h : kwEnd e = .fault) :
    Lane.kernelLeaf len e = .fault := by
  have hb : (e &&& Kwemu.V != 0 && e &&& (Kwemu.R ||| Kwemu.W ||| Kwemu.X) != 0) = false := by
    unfold kwEnd at h
    split at h
    · contradiction
    · rename_i hc
      exact Bool.eq_false_of_ne_true hc
  simp only [Lane.kernelLeaf, checkedAdd_any]
  split
  · exfalso
    unfold_bits
    bv_decide
  · rfl

/-- A shadow leaf comes from a PTE kwemu's walk ends on: V set, and R, W or X set. -/
theorem leafAttr_valid (len e d : Word) (hd : Lane.leafAttr (Lane.kernelLeaf len e) = some d) :
    (e &&& Kwemu.V != 0 && e &&& (Kwemu.R ||| Kwemu.W ||| Kwemu.X) != 0) = true := by
  cases hb : (e &&& Kwemu.V != 0 && e &&& (Kwemu.R ||| Kwemu.W ||| Kwemu.X) != 0)
  · have h : kwEnd e = .fault := by
      unfold kwEnd
      rw [hb]
      rfl
    rw [kernelLeaf_of_kwEnd len e h] at hd
    simp [Lane.leafAttr] at hd
  · rfl

/-- L1.d Walk, over every memory content: the `len` bytes from address 0, with any word at each
byte address.

1. Safety. An entry the lane's walk finds is the one kwemu's walk ends on: none of kwemu's loads
   leaves the memory, and it gives that leaf, or a fault when the entry is not one.
2. The lane reads only 8-aligned words inside `[0, len)`: no other word changes its answer.
3. It refuses every address with a bit above 47.
4. Agreement. When the root entry's address `pgd + 8 * idx3` is 8-aligned and does not wrap,
   a load of kwemu's walk leaves the memory (`.trap`), or both find the same leaf entry, or both
   refuse. Outside that, the lane refuses at the root where kwemu reads an unaligned or wrapped
   address: the lane is stricter.

`.trap` is a load that leaves the memory. The deployed 32-bit kernel traps there or, at 2^32 and
above, may read the address modulo 2^32 (`Wall/Kwemu.lean`); the lane refuses in both cases. -/
theorem l1_walk_agrees (len : Word) (word : Word → Word) (pgd va : Word) :
    (∀ t e, Lane.leafEntry (memOf len word) pgd va = some (t, e) →
      Kwemu.walk (memOf len word) pgd va =
        if e &&& Kwemu.V != 0 && e &&& (Kwemu.R ||| Kwemu.W ||| Kwemu.X) != 0 then .leaf e
        else .fault) ∧
    (∀ word', (∀ a, a &&& 7 = 0 → a.toNat + 8 ≤ len.toNat → word' a = word a) →
      Lane.leafEntry (memOf len word') pgd va = Lane.leafEntry (memOf len word) pgd va) ∧
    (va >>> 48 ≠ 0 → Lane.leafEntry (memOf len word) pgd va = none) ∧
    (pgd &&& 7 = 0 →
      pgd.setWidth 65 + (Lane.index va 3).setWidth 65 * 8 < 0x1_0000_0000_0000_0000 →
      Kwemu.walk (memOf len word) pgd va = .trap ∨
      (∃ t e, Lane.leafEntry (memOf len word) pgd va = some (t, e) ∧
        Kwemu.walk (memOf len word) pgd va = .leaf e) ∨
      (Kwemu.walk (memOf len word) pgd va = .fault ∧
        Lane.walk (memOf len word) len pgd va = .fault)) := by
  have safe : ∀ t e, Lane.leafEntry (memOf len word) pgd va = some (t, e) →
      Kwemu.walk (memOf len word) pgd va = kwEnd e := by
    intro t e h
    unfold Lane.leafEntry at h
    unfold Kwemu.walk
    split at h
    · contradiction
    · rename_i hva
      rw [ite_eq_right hva]
      exact safe_from _ va 3 pgd t e h
  refine ⟨safe, ?_, ?_, ?_⟩
  · intro word' hw
    unfold Lane.leafEntry
    split
    · rfl
    · exact frame_from len word word' hw va 3 pgd
  · intro hva
    unfold Lane.leafEntry
    rw [ite_eq_left (bne_iff_ne.mpr hva)]
  · intro ha hw
    cases hk : Kwemu.walk (memOf len word) pgd va with
    | trap => exact Or.inl rfl
    | leaf e =>
      refine Or.inr (Or.inl ?_)
      unfold Kwemu.walk at hk
      split at hk
      · contradiction
      · rename_i hva
        obtain ⟨t, ht⟩ := agree_from _ va 3 pgd e ha hw hk
        refine ⟨t, e, ?_, rfl⟩
        unfold Lane.leafEntry
        rw [ite_eq_right hva]
        exact ht
    | fault =>
      refine Or.inr (Or.inr ⟨rfl, ?_⟩)
      unfold Lane.walk
      split
      · rfl
      · rename_i t e h
        have := safe t e h
        rw [hk] at this
        exact kernelLeaf_of_kwEnd len e this.symm

/-- The memory of `walk.txt`'s `found` case, 16 KiB: the root table in page 0 and one table in
each of pages 1 to 3 on the way to the leaf entry `0xd7` (page 0 with V R W U A D) for the address
`0x80_8060_4000`. -/
private def foundWord (a : Word) : Word :=
  if a = 0x8 then 0x401 else if a = 0x1010 then 0x801 else if a = 0x2018 then 0xc01
  else if a = 0x3020 then 0xd7 else 0

/-- Part 1: the lane finds the entry, and kwemu's walk ends on it. -/
example : Kwemu.walk (memOf 0x4000 foundWord) 0 0x80_8060_4000 = .leaf 0xd7 := by
  rw [(l1_walk_agrees 0x4000 foundWord 0 0x80_8060_4000).1 0x3000 0xd7 (by decide)]
  decide

/-- Part 2: any word unaligned or outside the memory may change. -/
example : Lane.leafEntry (memOf 0x4000 fun a =>
      if a &&& 7 = 0 ∧ a.toNat + 8 ≤ (0x4000 : Word).toNat then foundWord a else 0x53)
      0 0x80_8060_4000 =
    Lane.leafEntry (memOf 0x4000 foundWord) 0 0x80_8060_4000 :=
  (l1_walk_agrees 0x4000 foundWord 0 0x80_8060_4000).2.1 _ fun _ ha hin => ite_eq_left ⟨ha, hin⟩

/-- Part 3: the address 2^48. -/
example : Lane.leafEntry (memOf 0x4000 foundWord) 0 0x1_0000_0000_0000 = none :=
  (l1_walk_agrees 0x4000 foundWord 0 0x1_0000_0000_0000).2.2.1 (by decide)

/-- Part 4: a page-aligned root. -/
example : Kwemu.walk (memOf 0x4000 foundWord) 0 0x80_8060_4000 = .trap ∨
    (∃ t e, Lane.leafEntry (memOf 0x4000 foundWord) 0 0x80_8060_4000 = some (t, e) ∧
      Kwemu.walk (memOf 0x4000 foundWord) 0 0x80_8060_4000 = .leaf e) ∨
    (Kwemu.walk (memOf 0x4000 foundWord) 0 0x80_8060_4000 = .fault ∧
      Lane.walk (memOf 0x4000 foundWord) 0x4000 0 0x80_8060_4000 = .fault) :=
  (l1_walk_agrees 0x4000 foundWord 0 0x80_8060_4000).2.2.2 (by decide) (by decide)

end Wall
