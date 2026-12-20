-- SPDX-License-Identifier: MIT
-- Copyright (C) 2026 unkernel contributors

import Wall

/-!
The descriptor constants `l1_shape` and `l1_inside` are stated with, as literal words, so a change
of a constant in the model cannot change what those theorems say without failing `lake build`.
-/

namespace Wall

/-- Every shadow leaf's fixed bits: page descriptor (0b11), AttrIndx 0, inner shareable (bits 9:8),
AF (bit 10), nG (bit 11) and PXN (bit 53). -/
example : Lane.LEAF = 0x0020_0000_0000_0f03 := by decide

/-- The output address, bits 47 to 12. -/
example : Lane.OA = 0x0000_ffff_ffff_f000 := by decide

/-- AP[2:1], bits 7 and 6. -/
example : Lane.AP = 0x0000_0000_0000_00c0 := by decide

/-- UXN, bit 54. -/
example : Lane.UXN = 0x0040_0000_0000_0000 := by decide

end Wall
