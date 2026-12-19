-- SPDX-License-Identifier: MIT
-- Copyright (C) 2026 unkernel contributors

import Wall.Kwemu

/-!
Arm's EL0 access rules for the stage 1 descriptors the lane writes, read from the Arm Architecture
Reference Manual for A-profile (DDI 0487), chapter "The AArch64 Virtual Memory System Architecture",
for the configuration the lane uses: the EL1&0 translation regime, 4 KiB granule, SCTLR_EL1.WXN = 0,
hierarchical permissions enabled (TCR_EL1.HPD0 = 0), no permission indirection and no permission
overlays.
-/

namespace Wall.Arm

/-- What EL0 may do through a descriptor. -/
structure Rights where
  read : Bool
  write : Bool
  exec : Bool
  deriving DecidableEq, Repr

def Rights.allows (r : Rights) : Access → Bool
  | .read => r.read
  | .write => r.write
  | .exec => r.exec

/-- The EL0 rights of a last-level (level 3) descriptor `d`.

Arm ARM (DDI 0487), "Translation table descriptor formats" (the page descriptor: bits[1:0] = 0b11 at
level 3; 0b01 there is reserved and, like bit 0 clear, faults) and "Memory access control" (stage 1
data access permissions: AP[1], bit 6, gives EL0 access, and AP[2], bit 7, makes it read-only;
instruction execution permissions: UXN, bit 54, forbids EL0 execution, whatever AP says; with
SCTLR_EL1.WXN = 0 a writable page stays executable).

Two bits only the hardware-update features read are taken at their most permissive, so these rights
are the most any TCR_EL1.HA and TCR_EL1.HD allow ("Hardware updates to the translation tables"): AF is
ignored (with HA = 0, AF = 0 faults instead), and DBM, bit 51, makes an EL0-readable page writable
(with HD = 1 the CPU clears AP[2] on the write). More rights here only make every theorem that bounds
what the CPU grants stronger. -/
def el0Page (d : Word) : Rights :=
  let page := d &&& 0b11 == 0b11
  let el0 := d &&& (1 <<< 6) != 0
  let readOnly := d &&& (1 <<< 7) != 0
  let dbm := d &&& (1 <<< 51) != 0
  let uxn := d &&& (1 <<< 54) != 0
  { read := page && el0, write := page && el0 && (!readOnly || dbm), exec := page && !uxn }

/-- Whether a table descriptor `t` takes EL0 rights away from everything below it.

Arm ARM (DDI 0487), "Translation table descriptor formats" (the table descriptor) and "Memory access
control" (hierarchical permissions): APTable[0], bit 61, forbids EL0 access; APTable[1], bit 62,
forbids writes; UXNTable, bit 60, forbids EL0 execution. -/
def el0Table (t : Word) : Bool :=
  t &&& (0b111 <<< 60) != 0

end Wall.Arm
