-- SPDX-License-Identifier: MIT
-- Copyright (C) 2026 unkernel contributors

import WallVectors.Basic
import Wall.Arm
import Wall.Lane

/-!
`leaf.txt`: one kernel PTE and one memory length per case, with what the model's `kernel_leaf`,
`leaf_attr`, `Walk::allows` and `judge` give, and Arm's EL0 rights through the leaf.
-/

namespace Wall.Vectors.Leaf

open Wall Wall.Vectors

/-- The seed: "leaf" in ASCII. -/
def seed : Word := 0x6c656166

def accessText : Access → String
  | .read => "read"
  | .write => "write"
  | .exec => "exec"

def flagText (b : Bool) : String := if b then "1" else "0"

def mark (b : Bool) (c : Char) : Char := if b then c else '-'

/-- A lane walk: `fault`, or `<pa>/<rwxd>` with `-` for each flag that is off. -/
def walkText : Lane.Walk → String
  | .fault => "fault"
  | .leaf pa r w x d =>
    hex64 pa ++ "/" ++ String.ofList [mark r 'r', mark w 'w', mark x 'x', mark d 'd']

def rightsText (r : Arm.Rights) : String :=
  String.ofList [mark r.read 'r', mark r.write 'w', mark r.exec 'x']

/-- The descriptor the `judge` field checks: the leaf with every EL0 right turned on, or `e` read as
a descriptor when `leaf_attr` gives none. -/
def probe (e : Word) : Option Word → Word
  | some d => (d &&& ~~~(Lane.AP ||| Lane.UXN)) ||| Lane.AP_EL0_RW
  | none => e

structure Case where
  cls : String
  len : Word
  e : Word
  access : Access

/-- Output-address classes: name, memory length and PPN. -/
def oaClasses : List (String × Word × Word) :=
  [("zero", 0x10000, 0),
   ("last", 0x10000, 0xf),
   ("end", 0x10000, 0x10),
   ("top32", 0x1_0000_0000, 0xfffff),
   ("oa48", 0x1_0000_0000_4000, 0x10_0000_0000),
   ("ppn-ones", 0xffff_ffff_ffff_c000, 0xfff_ffff_ffff)]

/-- High-bit classes: name and the bits set above the PPN or between the flags and the PPN. -/
def highClasses : List (String × Word) :=
  [("none", 0),
   ("b8-9", 0x300),
   ("b63", 0x8000_0000_0000_0000),
   ("b54-62", 0x7fc0_0000_0000_0000),
   ("b54-63", 0xffc0_0000_0000_0000)]

def accesses : List Access := [.read, .write, .exec]

/-- Every low byte (V R W X U G A D) for each address and high-bit class, each access. -/
def enumerated : List Case := Id.run do
  let mut out := #[]
  for (oa, len, ppn) in oaClasses do
    for (high, bits) in highClasses do
      for low in List.range 256 do
        for a in accesses do
          out := out.push
            { cls := s!"{oa}+{high}", len, e := (ppn <<< 10) ||| BitVec.ofNat 64 low ||| bits,
              access := a }
  return out.toList

def randomPairs : Nat := 2000

/-- Pair `i`: draws `e` and `len = 16 KiB * (1 + d % 2^18)`; an odd pair also draws a PPN inside the
memory and sets V, U and A. -/
def randomPair (i : Nat) : StateM Word (List Case) := do
  let e ← rand
  let len := 0x4000 * (1 + (← rand) % 0x40000)
  let (cls, e) ← if i % 2 == 0 then pure ("random", e) else do
    let ppn := (← rand) % (len >>> 12)
    pure ("random-inside",
      (e &&& ~~~(Lane.Pte.PPN_MASK <<< 10)) ||| (ppn <<< 10) |||
        Lane.Pte.V ||| Lane.Pte.U ||| Lane.Pte.A)
  return accesses.map fun a => { cls, len, e, access := a }

def random : List Case :=
  (Id.run (((List.range randomPairs).mapM randomPair).run' seed)).flatten

def cases : Array Case := (enumerated ++ random).toArray

/-- `leaf <class> <len> <e> <access> <kernel_leaf> <leaf_attr|none> <arm rwx> <allows> <judge>`. -/
def caseLine (c : Case) : String :=
  let w := Lane.kernelLeaf c.len c.e
  let d := Lane.leafAttr w
  let arm := (d.map Arm.el0Page).getD ⟨false, false, false⟩
  " ".intercalate ["leaf", c.cls, hex64 c.len, hex64 c.e, accessText c.access, walkText w,
    (d.map hex64).getD "none", rightsText arm, flagText (w.allows c.access),
    flagText (Lane.judge (probe c.e d) w)]

/-- Cases start on line 2, after the header. -/
def firstLine : Nat := 2

def lines (_ : Unit) : Array String :=
  #[header "leaf" seed] ++ cases.map caseLine

def bitsText (e : Word) (names : List (Nat × String)) : String :=
  " ".intercalate (names.filterMap fun (i, n) => if e.getLsbD i then some n else none)

def flagNames : List (Nat × String) :=
  [(0, "V"), (1, "R"), (2, "W"), (3, "X"), (4, "U"), (5, "G"), (6, "A"), (7, "D"), (8, "b8"),
   (9, "b9")]

def dump (id : String) : Except String String := do
  let some line := id.toNat? | throw s!"leaf.txt: case ids are line numbers, not {id}"
  let some c := if line < firstLine then none else cases[line - firstLine]?
    | throw s!"leaf.txt: no case on line {line}"
  let w := Lane.kernelLeaf c.len c.e
  let d := Lane.leafAttr w
  let kw := accesses.map fun a => s!"{accessText a} {flagText (Kwemu.allows c.e a)}"
  return "\n".intercalate [
    s!"leaf.txt line {line}: class {c.cls}, access {accessText c.access}",
    s!"len {hex64 c.len}",
    s!"e {hex64 c.e}: {bitsText c.e flagNames}",
    s!"  pa {hex64 (Lane.ptePa c.e)}, bits 54-63 {hex64 (c.e &&& 0xffc0_0000_0000_0000)}",
    s!"kwemu allows: {", ".intercalate kw}",
    s!"kernel_leaf {walkText w}",
    s!"leaf_attr {(d.map hex64).getD "none"}",
    s!"arm el0 rights {rightsText ((d.map Arm.el0Page).getD ⟨false, false, false⟩)}",
    s!"Walk::allows {flagText (w.allows c.access)}",
    s!"judge probe {hex64 (probe c.e d)}: {flagText (Lane.judge (probe c.e d) w)}"]

end Wall.Vectors.Leaf

namespace Wall.Vectors

def leaf : VectorFile :=
  { name := "leaf.txt", lines := Leaf.lines, dump := Leaf.dump }

end Wall.Vectors
