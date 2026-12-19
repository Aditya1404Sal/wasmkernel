-- SPDX-License-Identifier: MIT
-- Copyright (C) 2026 unkernel contributors

import WallVectors.Basic

/-!
`selftest.txt`: FNV-1a 64 over word lists, so the Rust reader and hash are checked against Lean's.
-/

namespace Wall.Vectors.Selftest

open Wall Wall.Vectors

/-- The seed: "wall" in ASCII. -/
def seed : Word := 0x77616c6c

/-- A list of 1 to 64 random words. -/
def randomList : StateM Word (List Word) := do
  let n := 1 + (← rand).toNat % 64
  (List.range n).mapM fun _ => rand

/-- The empty list, `[0]`, `[2^64 - 1]`, then 16 random lists from `seed`. -/
def cases : List (List Word) :=
  [[], [0], [BitVec.allOnes 64]] ++
    Id.run (((List.range 16).mapM fun _ => randomList).run' seed)

/-- `fnv <n> <w1> ... <wn> <hash>`. -/
def caseLine (ws : List Word) : String :=
  " ".intercalate (["fnv", toString ws.length] ++ ws.map hex64 ++ [hex64 (fnv1a64 ws)])

/-- Cases start on line 2, after the header. -/
def firstLine : Nat := 2

def lines (_ : Unit) : Array String :=
  #[header "selftest" seed] ++ (cases.map caseLine).toArray

def dump (id : String) : Except String String := do
  let some line := id.toNat? | throw s!"selftest.txt: case ids are line numbers, not {id}"
  let some ws := if line < firstLine then none else cases[line - firstLine]?
    | throw s!"selftest.txt: no case on line {line}"
  let words := ws.zipIdx.map fun (w, i) => s!"word {i} {hex64 w}"
  return "\n".intercalate
    ([s!"selftest.txt line {line}", s!"n {ws.length}"] ++ words ++ [s!"hash {hex64 (fnv1a64 ws)}"])

end Wall.Vectors.Selftest

namespace Wall.Vectors

def selftest : VectorFile :=
  { name := "selftest.txt", lines := Selftest.lines, dump := Selftest.dump }

end Wall.Vectors
