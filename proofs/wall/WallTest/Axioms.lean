-- SPDX-License-Identifier: MIT
-- Copyright (C) 2026 unkernel contributors

import Wall

/-!
The axioms of every main theorem, pinned: `lake build` fails if one of them comes to depend on
another axiom (a `sorry` shows up as `sorryAx`). Besides Lean's `propext`, `Classical.choice` and
`Quot.sound`, each `<declaration>._native.bv_decide.ax_<n>` or `._native.native_decide.ax_<n>` is
the axiom Lean adds for one check that `bv_decide` or `native_decide` ran as compiled code: it
trusts that the compiled check returned true. Each expected message is the printed one; a line
break in it matches a space.
-/

/--
info: 'Wall.l1_rights' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Wall.l1_rights._native.bv_decide.ax_1_42,
 Wall.l1_rights._native.bv_decide.ax_1_47,
 Wall.l1_rights._native.bv_decide.ax_1_52]
-/
#guard_msgs in
#print axioms Wall.l1_rights

/--
info: 'Wall.l1_inside' depends on axioms: [propext, Classical.choice, Quot.sound,
Wall.l1_inside._native.bv_decide.ax_1_42]
-/
#guard_msgs in
#print axioms Wall.l1_inside

/--
info: 'Wall.l1_below_host' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Wall.l1_below_host._native.bv_decide.ax_1_5,
 Wall.l1_inside._native.bv_decide.ax_1_42]
-/
#guard_msgs in
#print axioms Wall.l1_below_host

/--
info: 'Wall.l1_shape' depends on axioms: [propext, Classical.choice, Quot.sound,
Wall.l1_shape._native.bv_decide.ax_1_42]
-/
#guard_msgs in
#print axioms Wall.l1_shape

/--
info: 'Wall.l1_progress' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Wall.l1_progress._native.bv_decide.ax_1_42,
 Wall.l1_progress._native.bv_decide.ax_1_47,
 Wall.l1_progress._native.bv_decide.ax_1_52,
 Wall.l1_progress._native.bv_decide.ax_1_58,
 Wall.l1_progress._native.bv_decide.ax_1_63,
 Wall.l1_progress._native.bv_decide.ax_1_68,
 Wall.l1_progress._native.bv_decide.ax_1_73,
 Wall.l1_progress._native.bv_decide.ax_1_78,
 Wall.l1_progress._native.bv_decide.ax_1_83,
 Wall.l1_progress._native.bv_decide.ax_1_88,
 Wall.l1_progress._native.bv_decide.ax_1_93,
 Wall.l1_progress._native.bv_decide.ax_1_98]
-/
#guard_msgs in
#print axioms Wall.l1_progress

/--
info: 'Wall.l1_judge_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Wall.l1_judge_sound._native.bv_decide.ax_1_42,
 Wall.l1_judge_sound._native.bv_decide.ax_1_47,
 Wall.l1_judge_sound._native.bv_decide.ax_1_52,
 Wall.l1_judge_sound._native.bv_decide.ax_1_57,
 Wall.l1_judge_sound._native.bv_decide.ax_1_62,
 Wall.l1_judge_sound._native.bv_decide.ax_1_67,
 Wall.l1_judge_sound._native.bv_decide.ax_1_72,
 Wall.l1_judge_sound._native.bv_decide.ax_1_77,
 Wall.l1_judge_sound._native.bv_decide.ax_1_82]
-/
#guard_msgs in
#print axioms Wall.l1_judge_sound

/--
info: 'Wall.l1_walk_agrees' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Wall.entry_addr._native.bv_decide.ax_1_10,
 Wall.entry_addr._native.bv_decide.ax_1_5,
 Wall.index_le._native.bv_decide.ax_1_5,
 Wall.kernelLeaf_of_kwEnd._native.bv_decide.ax_1_41,
 Wall.pte_table._native.bv_decide.ax_1_40,
 Wall.pte_table._native.bv_decide.ax_1_45]
-/
#guard_msgs in
#print axioms Wall.l1_walk_agrees

/--
info: 'Wall.l2_stage2_disjoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Wall.slots_checked._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms Wall.l2_stage2_disjoint

/-- info: 'Wall.l2_stage2_rights' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Wall.l2_stage2_rights

/--
info: 'Wall.l2_ttbr1_no_el0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Wall.el1_checked._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms Wall.l2_ttbr1_no_el0

/--
info: 'Wall.l2_ttbr_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Wall.l2_ttbr_roots._native.bv_decide.ax_1_16]
-/
#guard_msgs in
#print axioms Wall.l2_ttbr_roots

/--
info: 'Wall.l2_ttbr0_inside' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Wall.l1_below_host._native.bv_decide.ax_1_5,
 Wall.l1_inside._native.bv_decide.ax_1_42,
 Wall.table_desc_oa._native.bv_decide.ax_1_11,
 Wall.table_desc_oa._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms Wall.l2_ttbr0_inside

/-- info: 'Wall.l2_registers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Wall.l2_registers

/-- info: 'Wall.l2_asids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Wall.l2_asids

/-- info: 'Wall.hw_vmall_empties' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Wall.hw_vmall_empties

/-- info: 'Wall.hw_asid_removes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Wall.hw_asid_removes

/-- info: 'Wall.hw_va_removes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Wall.hw_va_removes

/-- info: 'Wall.hw_va_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Wall.hw_va_fresh

/-- info: 'Wall.stub_entry_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Wall.stub_entry_covers

/-- info: 'Wall.stub_entry_covers_op' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Wall.stub_entry_covers_op
