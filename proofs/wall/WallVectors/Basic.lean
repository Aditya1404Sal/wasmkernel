-- SPDX-License-Identifier: MIT
-- Copyright (C) 2026 unkernel contributors

import Wall.Basic

/-!
What every vector file shares: how words are written, the header line, the seeded generator, and the
record the writer keeps for each file.
-/

namespace Wall.Vectors

open Wall

/-- The format version in every header; bump it when a line format changes. -/
def formatVersion : Nat := 1

/-- A word as `0x` and 16 lowercase hex digits. -/
def hex64 (w : Word) : String :=
  let digits := Nat.toDigits 16 w.toNat
  "0x" ++ String.ofList (List.replicate (16 - digits.length) '0' ++ digits)

/-- The first line of a vector file: format version, kind and seed. -/
def header (kind : String) (seed : Word) : String :=
  s!"# format {formatVersion} kind {kind} seed {hex64 seed}"

/-- The next SplitMix64 output, threading the generator's state. -/
def rand : StateM Word Word :=
  modifyGet fun s => (SplitMix64.next s).swap

/-- One file in `vectors/`: its name, its lines without line ends, and the full state of one case. -/
structure VectorFile where
  name : String
  lines : Unit → Array String
  /-- The `--dump` text for a case id, or why there is none. -/
  dump : String → Except String String

end Wall.Vectors
