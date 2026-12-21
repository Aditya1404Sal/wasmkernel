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

/--
info: 'Wall.l2_asids' depends on axioms: [propext, Classical.choice, Quot.sound,
Wall.l2_ttbr_roots._native.bv_decide.ax_1_16]
-/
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

/--
info: 'Wall.inv_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_12,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_17,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_22,
 Wall.Shadow.desc_low._native.bv_decide.ax_1_6]
-/
#guard_msgs in
#print axioms Wall.inv_new

/--
info: 'Wall.inv_fill' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Wall.l1_shape._native.bv_decide.ax_1_42,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_12,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_17,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_22,
 Wall.Shadow.desc_low._native.bv_decide.ax_1_6,
 Wall.Shadow.leaf_shape._native.bv_decide.ax_1_7,
 Wall.Shadow.page_eq_of_index._native.bv_decide.ax_1_7]
-/
#guard_msgs in
#print axioms Wall.inv_fill

/--
info: 'Wall.inv_clearRange' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_12,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_17,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_22,
 Wall.Shadow.desc_low._native.bv_decide.ax_1_6,
 Wall.Shadow.page_base._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms Wall.inv_clearRange

/--
info: 'Wall.inv_clearAll' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_12,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_17,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_22,
 Wall.Shadow.desc_low._native.bv_decide.ax_1_6]
-/
#guard_msgs in
#print axioms Wall.inv_clearAll

/--
info: 'Wall.inv_takePending' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_12,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_17,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_22,
 Wall.Shadow.desc_low._native.bv_decide.ax_1_6]
-/
#guard_msgs in
#print axioms Wall.inv_takePending

/--
info: 'Wall.fill_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Wall.l1_shape._native.bv_decide.ax_1_42,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_12,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_17,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_22,
 Wall.Shadow.desc_low._native.bv_decide.ax_1_6,
 Wall.Shadow.leaf_shape._native.bv_decide.ax_1_7,
 Wall.Shadow.page_eq_of_index._native.bv_decide.ax_1_7]
-/
#guard_msgs in
#print axioms Wall.fill_frame

/--
info: 'Wall.inv_hw_words' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Wall.l1_inside._native.bv_decide.ax_1_42,
 Wall.l1_shape._native.bv_decide.ax_1_42,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_12,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_17,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_22,
 Wall.Shadow.desc_low._native.bv_decide.ax_1_6,
 Wall.Shadow.leaf_shape._native.bv_decide.ax_1_7]
-/
#guard_msgs in
#print axioms Wall.inv_hw_words

/--
info: 'Wall.fill_old_levels' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Wall.l1_inside._native.bv_decide.ax_1_42,
 Wall.l1_shape._native.bv_decide.ax_1_42,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_12,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_17,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_22,
 Wall.Shadow.desc_low._native.bv_decide.ax_1_6,
 Wall.Shadow.leaf_shape._native.bv_decide.ax_1_7,
 Wall.Shadow.page_eq_of_index._native.bv_decide.ax_1_7]
-/
#guard_msgs in
#print axioms Wall.fill_old_levels

/--
info: 'Wall.pool_access_inside' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_12,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_17,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_22]
-/
#guard_msgs in
#print axioms Wall.pool_access_inside

/--
info: 'Wall.coverage_fill' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Wall.l1_shape._native.bv_decide.ax_1_42,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_12,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_17,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_22,
 Wall.Shadow.desc_low._native.bv_decide.ax_1_6,
 Wall.Shadow.leaf_shape._native.bv_decide.ax_1_7,
 Wall.Shadow.page_eq_of_index._native.bv_decide.ax_1_7]
-/
#guard_msgs in
#print axioms Wall.coverage_fill

/--
info: 'Wall.coverage_clearRange' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_12,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_17,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_22,
 Wall.Shadow.desc_low._native.bv_decide.ax_1_6,
 Wall.Shadow.page_base._native.bv_decide.ax_1_5]
-/
#guard_msgs in
#print axioms Wall.coverage_clearRange

/--
info: 'Wall.coverage_clearAll' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_12,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_17,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_22]
-/
#guard_msgs in
#print axioms Wall.coverage_clearAll

/-- info: 'Wall.merge_widens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Wall.merge_widens

/-- info: 'Wall.words_widens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Wall.words_widens

/--
info: 'Wall.walks_in_pool' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Wall.l1_inside._native.bv_decide.ax_1_42,
 Wall.l1_shape._native.bv_decide.ax_1_42,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_12,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_17,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_22,
 Wall.Shadow.desc_low._native.bv_decide.ax_1_6,
 Wall.Shadow.leaf_shape._native.bv_decide.ax_1_7]
-/
#guard_msgs in
#print axioms Wall.walks_in_pool

/--
info: 'Wall.walks_from_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Wall.l1_inside._native.bv_decide.ax_1_42,
 Wall.l1_shape._native.bv_decide.ax_1_42,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_12,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_17,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_22,
 Wall.Shadow.desc_low._native.bv_decide.ax_1_6,
 Wall.Shadow.leaf_shape._native.bv_decide.ax_1_7]
-/
#guard_msgs in
#print axioms Wall.walks_from_root

/--
info: 'Wall.fill_old_walks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Wall.l1_inside._native.bv_decide.ax_1_42,
 Wall.l1_shape._native.bv_decide.ax_1_42,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_12,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_17,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_22,
 Wall.Shadow.desc_low._native.bv_decide.ax_1_6,
 Wall.Shadow.leaf_shape._native.bv_decide.ax_1_7,
 Wall.Shadow.page_eq_of_index._native.bv_decide.ax_1_7]
-/
#guard_msgs in
#print axioms Wall.fill_old_walks

/--
info: 'Wall.clears_old_walks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Wall.l1_inside._native.bv_decide.ax_1_42,
 Wall.l1_shape._native.bv_decide.ax_1_42,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_12,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_17,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_22,
 Wall.Shadow.desc_low._native.bv_decide.ax_1_6,
 Wall.Shadow.leaf_shape._native.bv_decide.ax_1_7,
 Wall.Shadow.page_base._native.bv_decide.ax_1_5,
 Wall.Shadow.page_eq_of_index._native.bv_decide.ax_1_7]
-/
#guard_msgs in
#print axioms Wall.clears_old_walks

/--
info: 'Wall.RSys.reach_rgood' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Wall.covers_hits._native.bv_decide.ax_1_5,
 Wall.entry_addr._native.bv_decide.ax_1_10,
 Wall.entry_addr._native.bv_decide.ax_1_5,
 Wall.index_le._native.bv_decide.ax_1_5,
 Wall.kernelLeaf_of_kwEnd._native.bv_decide.ax_1_41,
 Wall.l1_inside._native.bv_decide.ax_1_42,
 Wall.l1_rights._native.bv_decide.ax_1_42,
 Wall.l1_rights._native.bv_decide.ax_1_47,
 Wall.l1_rights._native.bv_decide.ax_1_52,
 Wall.l1_shape._native.bv_decide.ax_1_42,
 Wall.l2_ttbr_roots._native.bv_decide.ax_1_16,
 Wall.pte_table._native.bv_decide.ax_1_40,
 Wall.pte_table._native.bv_decide.ax_1_45,
 Wall.Hw.asPage_page._native.bv_decide.ax_1_10,
 Wall.Shadow.bit0_of_isLeaf._native.bv_decide.ax_1_10,
 Wall.Shadow.bit0_of_isLeaf._native.bv_decide.ax_1_5,
 Wall.Shadow.bit0_of_isTable._native.bv_decide.ax_1_5,
 Wall.Shadow.clearIn_gone._native.bv_decide.ax_1_11,
 Wall.Shadow.clearRange_clears._native.bv_decide.ax_1_11,
 Wall.Shadow.clearRange_clears._native.bv_decide.ax_1_5,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_12,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_17,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_22,
 Wall.Shadow.desc_low._native.bv_decide.ax_1_6,
 Wall.Shadow.index_untag._native.bv_decide.ax_1_10,
 Wall.Shadow.index_untag._native.bv_decide.ax_1_15,
 Wall.Shadow.index_untag._native.bv_decide.ax_1_20,
 Wall.Shadow.index_untag._native.bv_decide.ax_1_25,
 Wall.Shadow.leafOf_page._native.bv_decide.ax_1_13,
 Wall.Shadow.leafOf_page._native.bv_decide.ax_1_18,
 Wall.Shadow.leafOf_page._native.bv_decide.ax_1_23,
 Wall.Shadow.leafOf_page._native.bv_decide.ax_1_8,
 Wall.Shadow.leaf_shape._native.bv_decide.ax_1_7,
 Wall.Shadow.page_base._native.bv_decide.ax_1_5,
 Wall.Shadow.page_eq_of_index._native.bv_decide.ax_1_7,
 Wall.Shadow.untag_va._native.bv_decide.ax_1_8,
 Wall.Shadow.walk_leaf._native.bv_decide.ax_1_7]
-/
#guard_msgs in
#print axioms Wall.RSys.reach_rgood

/--
info: 'Wall.RSys.own_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Wall.covers_hits._native.bv_decide.ax_1_5,
 Wall.l1_inside._native.bv_decide.ax_1_42,
 Wall.l1_shape._native.bv_decide.ax_1_42,
 Wall.l2_ttbr_roots._native.bv_decide.ax_1_16,
 Wall.Hw.asPage_page._native.bv_decide.ax_1_10,
 Wall.Shadow.bit0_of_isLeaf._native.bv_decide.ax_1_10,
 Wall.Shadow.bit0_of_isLeaf._native.bv_decide.ax_1_5,
 Wall.Shadow.bit0_of_isTable._native.bv_decide.ax_1_5,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_12,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_17,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_22,
 Wall.Shadow.desc_low._native.bv_decide.ax_1_6,
 Wall.Shadow.index_untag._native.bv_decide.ax_1_10,
 Wall.Shadow.index_untag._native.bv_decide.ax_1_15,
 Wall.Shadow.index_untag._native.bv_decide.ax_1_20,
 Wall.Shadow.index_untag._native.bv_decide.ax_1_25,
 Wall.Shadow.leafOf_page._native.bv_decide.ax_1_13,
 Wall.Shadow.leafOf_page._native.bv_decide.ax_1_18,
 Wall.Shadow.leafOf_page._native.bv_decide.ax_1_23,
 Wall.Shadow.leafOf_page._native.bv_decide.ax_1_8,
 Wall.Shadow.leaf_shape._native.bv_decide.ax_1_7,
 Wall.Shadow.untag_va._native.bv_decide.ax_1_8,
 Wall.Shadow.walk_leaf._native.bv_decide.ax_1_7]
-/
#guard_msgs in
#print axioms Wall.RSys.own_new

/--
info: 'Wall.Smp.reach_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Wall.covers_hits._native.bv_decide.ax_1_5,
 Wall.entry_addr._native.bv_decide.ax_1_10,
 Wall.entry_addr._native.bv_decide.ax_1_5,
 Wall.index_le._native.bv_decide.ax_1_5,
 Wall.kernelLeaf_of_kwEnd._native.bv_decide.ax_1_41,
 Wall.l1_inside._native.bv_decide.ax_1_42,
 Wall.l1_rights._native.bv_decide.ax_1_42,
 Wall.l1_rights._native.bv_decide.ax_1_47,
 Wall.l1_rights._native.bv_decide.ax_1_52,
 Wall.l1_shape._native.bv_decide.ax_1_42,
 Wall.l2_ttbr_roots._native.bv_decide.ax_1_16,
 Wall.pte_table._native.bv_decide.ax_1_40,
 Wall.pte_table._native.bv_decide.ax_1_45,
 Wall.Hw.asPage_page._native.bv_decide.ax_1_10,
 Wall.Shadow.bit0_of_isLeaf._native.bv_decide.ax_1_10,
 Wall.Shadow.bit0_of_isLeaf._native.bv_decide.ax_1_5,
 Wall.Shadow.bit0_of_isTable._native.bv_decide.ax_1_5,
 Wall.Shadow.clearIn_gone._native.bv_decide.ax_1_11,
 Wall.Shadow.clearRange_clears._native.bv_decide.ax_1_11,
 Wall.Shadow.clearRange_clears._native.bv_decide.ax_1_5,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_12,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_17,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_22,
 Wall.Shadow.desc_low._native.bv_decide.ax_1_6,
 Wall.Shadow.index_untag._native.bv_decide.ax_1_10,
 Wall.Shadow.index_untag._native.bv_decide.ax_1_15,
 Wall.Shadow.index_untag._native.bv_decide.ax_1_20,
 Wall.Shadow.index_untag._native.bv_decide.ax_1_25,
 Wall.Shadow.leafOf_page._native.bv_decide.ax_1_13,
 Wall.Shadow.leafOf_page._native.bv_decide.ax_1_18,
 Wall.Shadow.leafOf_page._native.bv_decide.ax_1_23,
 Wall.Shadow.leafOf_page._native.bv_decide.ax_1_8,
 Wall.Shadow.leaf_shape._native.bv_decide.ax_1_7,
 Wall.Shadow.page_base._native.bv_decide.ax_1_5,
 Wall.Shadow.page_eq_of_index._native.bv_decide.ax_1_7,
 Wall.Shadow.untag_va._native.bv_decide.ax_1_8,
 Wall.Shadow.walk_leaf._native.bv_decide.ax_1_7]
-/
#guard_msgs in
#print axioms Wall.Smp.reach_view

/--
info: 'Wall.l3_no_stale' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Wall.covers_hits._native.bv_decide.ax_1_5,
 Wall.entry_addr._native.bv_decide.ax_1_10,
 Wall.entry_addr._native.bv_decide.ax_1_5,
 Wall.index_le._native.bv_decide.ax_1_5,
 Wall.kernelLeaf_of_kwEnd._native.bv_decide.ax_1_41,
 Wall.l1_inside._native.bv_decide.ax_1_42,
 Wall.l1_rights._native.bv_decide.ax_1_42,
 Wall.l1_rights._native.bv_decide.ax_1_47,
 Wall.l1_rights._native.bv_decide.ax_1_52,
 Wall.l1_shape._native.bv_decide.ax_1_42,
 Wall.l2_ttbr_roots._native.bv_decide.ax_1_16,
 Wall.pte_table._native.bv_decide.ax_1_40,
 Wall.pte_table._native.bv_decide.ax_1_45,
 Wall.Hw.asPage_page._native.bv_decide.ax_1_10,
 Wall.Shadow.bit0_of_isLeaf._native.bv_decide.ax_1_10,
 Wall.Shadow.bit0_of_isLeaf._native.bv_decide.ax_1_5,
 Wall.Shadow.bit0_of_isTable._native.bv_decide.ax_1_5,
 Wall.Shadow.clearIn_gone._native.bv_decide.ax_1_11,
 Wall.Shadow.clearRange_clears._native.bv_decide.ax_1_11,
 Wall.Shadow.clearRange_clears._native.bv_decide.ax_1_5,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_12,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_17,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_22,
 Wall.Shadow.desc_low._native.bv_decide.ax_1_6,
 Wall.Shadow.index_untag._native.bv_decide.ax_1_10,
 Wall.Shadow.index_untag._native.bv_decide.ax_1_15,
 Wall.Shadow.index_untag._native.bv_decide.ax_1_20,
 Wall.Shadow.index_untag._native.bv_decide.ax_1_25,
 Wall.Shadow.leafOf_page._native.bv_decide.ax_1_13,
 Wall.Shadow.leafOf_page._native.bv_decide.ax_1_18,
 Wall.Shadow.leafOf_page._native.bv_decide.ax_1_23,
 Wall.Shadow.leafOf_page._native.bv_decide.ax_1_8,
 Wall.Shadow.leaf_shape._native.bv_decide.ax_1_7,
 Wall.Shadow.page_base._native.bv_decide.ax_1_5,
 Wall.Shadow.page_eq_of_index._native.bv_decide.ax_1_7,
 Wall.Shadow.untag_va._native.bv_decide.ax_1_8,
 Wall.Shadow.walk_leaf._native.bv_decide.ax_1_7]
-/
#guard_msgs in
#print axioms Wall.l3_no_stale

/--
info: 'Wall.l3_remap_reset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Wall.covers_hits._native.bv_decide.ax_1_5,
 Wall.entry_addr._native.bv_decide.ax_1_10,
 Wall.entry_addr._native.bv_decide.ax_1_5,
 Wall.index_le._native.bv_decide.ax_1_5,
 Wall.kernelLeaf_of_kwEnd._native.bv_decide.ax_1_41,
 Wall.l1_inside._native.bv_decide.ax_1_42,
 Wall.l1_rights._native.bv_decide.ax_1_42,
 Wall.l1_rights._native.bv_decide.ax_1_47,
 Wall.l1_rights._native.bv_decide.ax_1_52,
 Wall.l1_shape._native.bv_decide.ax_1_42,
 Wall.l2_ttbr_roots._native.bv_decide.ax_1_16,
 Wall.pte_table._native.bv_decide.ax_1_40,
 Wall.pte_table._native.bv_decide.ax_1_45,
 Wall.Hw.asPage_page._native.bv_decide.ax_1_10,
 Wall.Shadow.bit0_of_isLeaf._native.bv_decide.ax_1_10,
 Wall.Shadow.bit0_of_isLeaf._native.bv_decide.ax_1_5,
 Wall.Shadow.bit0_of_isTable._native.bv_decide.ax_1_5,
 Wall.Shadow.clearIn_gone._native.bv_decide.ax_1_11,
 Wall.Shadow.clearRange_clears._native.bv_decide.ax_1_11,
 Wall.Shadow.clearRange_clears._native.bv_decide.ax_1_5,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_12,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_17,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_22,
 Wall.Shadow.desc_low._native.bv_decide.ax_1_6,
 Wall.Shadow.index_untag._native.bv_decide.ax_1_10,
 Wall.Shadow.index_untag._native.bv_decide.ax_1_15,
 Wall.Shadow.index_untag._native.bv_decide.ax_1_20,
 Wall.Shadow.index_untag._native.bv_decide.ax_1_25,
 Wall.Shadow.leafOf_page._native.bv_decide.ax_1_13,
 Wall.Shadow.leafOf_page._native.bv_decide.ax_1_18,
 Wall.Shadow.leafOf_page._native.bv_decide.ax_1_23,
 Wall.Shadow.leafOf_page._native.bv_decide.ax_1_8,
 Wall.Shadow.leaf_shape._native.bv_decide.ax_1_7,
 Wall.Shadow.page_base._native.bv_decide.ax_1_5,
 Wall.Shadow.page_eq_of_index._native.bv_decide.ax_1_7,
 Wall.Shadow.untag_va._native.bv_decide.ax_1_8,
 Wall.Shadow.walk_leaf._native.bv_decide.ax_1_7]
-/
#guard_msgs in
#print axioms Wall.l3_remap_reset

/--
info: 'Wall.l3_owing_walks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Wall.covers_hits._native.bv_decide.ax_1_5,
 Wall.entry_addr._native.bv_decide.ax_1_10,
 Wall.entry_addr._native.bv_decide.ax_1_5,
 Wall.index_le._native.bv_decide.ax_1_5,
 Wall.kernelLeaf_of_kwEnd._native.bv_decide.ax_1_41,
 Wall.l1_inside._native.bv_decide.ax_1_42,
 Wall.l1_rights._native.bv_decide.ax_1_42,
 Wall.l1_rights._native.bv_decide.ax_1_47,
 Wall.l1_rights._native.bv_decide.ax_1_52,
 Wall.l1_shape._native.bv_decide.ax_1_42,
 Wall.l2_ttbr_roots._native.bv_decide.ax_1_16,
 Wall.pte_table._native.bv_decide.ax_1_40,
 Wall.pte_table._native.bv_decide.ax_1_45,
 Wall.Hw.asPage_page._native.bv_decide.ax_1_10,
 Wall.Shadow.bit0_of_isLeaf._native.bv_decide.ax_1_10,
 Wall.Shadow.bit0_of_isLeaf._native.bv_decide.ax_1_5,
 Wall.Shadow.bit0_of_isTable._native.bv_decide.ax_1_5,
 Wall.Shadow.clearIn_gone._native.bv_decide.ax_1_11,
 Wall.Shadow.clearRange_clears._native.bv_decide.ax_1_11,
 Wall.Shadow.clearRange_clears._native.bv_decide.ax_1_5,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_12,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_17,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_22,
 Wall.Shadow.desc_low._native.bv_decide.ax_1_6,
 Wall.Shadow.index_untag._native.bv_decide.ax_1_10,
 Wall.Shadow.index_untag._native.bv_decide.ax_1_15,
 Wall.Shadow.index_untag._native.bv_decide.ax_1_20,
 Wall.Shadow.index_untag._native.bv_decide.ax_1_25,
 Wall.Shadow.leafOf_page._native.bv_decide.ax_1_13,
 Wall.Shadow.leafOf_page._native.bv_decide.ax_1_18,
 Wall.Shadow.leafOf_page._native.bv_decide.ax_1_23,
 Wall.Shadow.leafOf_page._native.bv_decide.ax_1_8,
 Wall.Shadow.leaf_shape._native.bv_decide.ax_1_7,
 Wall.Shadow.page_base._native.bv_decide.ax_1_5,
 Wall.Shadow.page_eq_of_index._native.bv_decide.ax_1_7,
 Wall.Shadow.untag_va._native.bv_decide.ax_1_8,
 Wall.Shadow.walk_leaf._native.bv_decide.ax_1_7]
-/
#guard_msgs in
#print axioms Wall.l3_owing_walks

/--
info: 'Wall.l3_legal_tlb' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Wall.covers_hits._native.bv_decide.ax_1_5,
 Wall.entry_addr._native.bv_decide.ax_1_10,
 Wall.entry_addr._native.bv_decide.ax_1_5,
 Wall.index_le._native.bv_decide.ax_1_5,
 Wall.kernelLeaf_of_kwEnd._native.bv_decide.ax_1_41,
 Wall.l1_inside._native.bv_decide.ax_1_42,
 Wall.l1_rights._native.bv_decide.ax_1_42,
 Wall.l1_rights._native.bv_decide.ax_1_47,
 Wall.l1_rights._native.bv_decide.ax_1_52,
 Wall.l1_shape._native.bv_decide.ax_1_42,
 Wall.l2_ttbr_roots._native.bv_decide.ax_1_16,
 Wall.pte_table._native.bv_decide.ax_1_40,
 Wall.pte_table._native.bv_decide.ax_1_45,
 Wall.Hw.asPage_page._native.bv_decide.ax_1_10,
 Wall.Shadow.bit0_of_isLeaf._native.bv_decide.ax_1_10,
 Wall.Shadow.bit0_of_isLeaf._native.bv_decide.ax_1_5,
 Wall.Shadow.bit0_of_isTable._native.bv_decide.ax_1_5,
 Wall.Shadow.clearIn_gone._native.bv_decide.ax_1_11,
 Wall.Shadow.clearRange_clears._native.bv_decide.ax_1_11,
 Wall.Shadow.clearRange_clears._native.bv_decide.ax_1_5,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_12,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_17,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_22,
 Wall.Shadow.desc_low._native.bv_decide.ax_1_6,
 Wall.Shadow.index_untag._native.bv_decide.ax_1_10,
 Wall.Shadow.index_untag._native.bv_decide.ax_1_15,
 Wall.Shadow.index_untag._native.bv_decide.ax_1_20,
 Wall.Shadow.index_untag._native.bv_decide.ax_1_25,
 Wall.Shadow.leafOf_page._native.bv_decide.ax_1_13,
 Wall.Shadow.leafOf_page._native.bv_decide.ax_1_18,
 Wall.Shadow.leafOf_page._native.bv_decide.ax_1_23,
 Wall.Shadow.leafOf_page._native.bv_decide.ax_1_8,
 Wall.Shadow.leaf_shape._native.bv_decide.ax_1_7,
 Wall.Shadow.page_base._native.bv_decide.ax_1_5,
 Wall.Shadow.page_eq_of_index._native.bv_decide.ax_1_7,
 Wall.Shadow.untag_va._native.bv_decide.ax_1_8,
 Wall.Shadow.walk_leaf._native.bv_decide.ax_1_7]
-/
#guard_msgs in
#print axioms Wall.l3_legal_tlb

/-- info: 'Wall.ring_protocol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Wall.ring_protocol

/-- info: 'Wall.would_relevel_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Wall.would_relevel_exact

/--
info: 'Wall.Shadow.fill_relevels' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_12,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_17,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_22]
-/
#guard_msgs in
#print axioms Wall.Shadow.fill_relevels

/--
info: 'Wall.fill_keeps_levels' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_12,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_17,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_22]
-/
#guard_msgs in
#print axioms Wall.fill_keeps_levels

/-- info: 'Wall.words_round_trip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Wall.words_round_trip

/--
info: 'Wall.ring_fill_walks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Wall.l1_inside._native.bv_decide.ax_1_42,
 Wall.l1_shape._native.bv_decide.ax_1_42,
 Wall.Shadow.bit0_of_isLeaf._native.bv_decide.ax_1_10,
 Wall.Shadow.bit0_of_isLeaf._native.bv_decide.ax_1_5,
 Wall.Shadow.bit0_of_isTable._native.bv_decide.ax_1_5,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_12,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_17,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_22,
 Wall.Shadow.desc_low._native.bv_decide.ax_1_6,
 Wall.Shadow.index_untag._native.bv_decide.ax_1_10,
 Wall.Shadow.index_untag._native.bv_decide.ax_1_15,
 Wall.Shadow.index_untag._native.bv_decide.ax_1_20,
 Wall.Shadow.index_untag._native.bv_decide.ax_1_25,
 Wall.Shadow.leaf_shape._native.bv_decide.ax_1_7,
 Wall.Shadow.page_eq_of_index._native.bv_decide.ax_1_7,
 Wall.Shadow.untag_va._native.bv_decide.ax_1_8,
 Wall.Shadow.walk_leaf._native.bv_decide.ax_1_7]
-/
#guard_msgs in
#print axioms Wall.ring_fill_walks

/--
info: 'Wall.ring_handover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Wall.l1_shape._native.bv_decide.ax_1_42,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_12,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_17,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_22,
 Wall.Shadow.desc_low._native.bv_decide.ax_1_6,
 Wall.Shadow.leaf_shape._native.bv_decide.ax_1_7,
 Wall.Shadow.page_base._native.bv_decide.ax_1_5,
 Wall.Shadow.page_eq_of_index._native.bv_decide.ax_1_7]
-/
#guard_msgs in
#print axioms Wall.ring_handover

/--
info: 'Wall.ring_quiet_owing_vm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Wall.l1_shape._native.bv_decide.ax_1_42,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_12,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_17,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_22,
 Wall.Shadow.desc_low._native.bv_decide.ax_1_6,
 Wall.Shadow.leaf_shape._native.bv_decide.ax_1_7,
 Wall.Shadow.page_base._native.bv_decide.ax_1_5,
 Wall.Shadow.page_eq_of_index._native.bv_decide.ax_1_7]
-/
#guard_msgs in
#print axioms Wall.ring_quiet_owing_vm

/--
info: 'Wall.Shadow.stores_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_12,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_17,
 Wall.Shadow.desc_bits._native.bv_decide.ax_1_22]
-/
#guard_msgs in
#print axioms Wall.Shadow.stores_apply
