-- SPDX-License-Identifier: MIT
-- Copyright (C) 2026 unkernel contributors

import WallVectors.Basic
import Wall.Tlb

/-!
`tlbops.txt`: `merge` for every pair of small TLB operations, and the data-page words `tlb_words`
gives for each.
-/

namespace Wall.Vectors.TlbOps

open Wall Wall.Vectors

/-- No random cases: every case is enumerated. -/
def seed : Word := 0

/-- A left operand's page `i` is `LEFT + i * 4096`, a right operand's `RIGHT + i * 4096`: the two
lists differ and a merged list is out of address order, so a merge that drops, sorts or reorders a
page changes the result. -/
def LEFT : Word := 0x0000_7000_0000_0000
def RIGHT : Word := 0x1000

/-- The longest page list: more than `Tlb.MAX_PAGES`. -/
def MAX_LIST : Nat := 40

/-- A small operation: one of the three flushes, or a page list of `n` pages. -/
inductive Small
  | none
  | asid
  | vm
  | pages (n : Nat)

def smalls : List Small := [.none, .asid, .vm] ++ (List.range (MAX_LIST + 1)).map .pages

def pageList (base : Word) (n : Nat) : List Word :=
  (List.range n).map fun i => base + BitVec.ofNat 64 (i * 4096)

def Small.op (base : Word) : Small → TlbOp
  | .none => .none
  | .asid => .asid
  | .vm => .vm
  | .pages n => .pages (pageList base n)

def Small.text : Small → String
  | .none => "none"
  | .asid => "asid"
  | .vm => "vm"
  | .pages n => s!"pages/{n}"

/-- A result: a page list as its length and FNV-1a 64 over its pages. -/
def resultText : TlbOp → String
  | .none => "none"
  | .asid => "asid"
  | .vm => "vm"
  | .pages p => s!"pages/{p.length}/{hex64 (fnv1a64 p)}"

inductive Case
  | merge (a b : Small)
  | words (a : Small)

def cases : Array Case :=
  (smalls.flatMap (fun a => smalls.map (Case.merge a)) ++ smalls.map Case.words).toArray

def bit (b : Bool) : String := if b then "1" else "0"

/-- `merge <a> <b> <result>`, `words <op> <vm_flush> <asid_flush> <tlbi_count> <pages-hash>`. -/
def caseLine : Case → String
  | .merge a b =>
    " ".intercalate ["merge", a.text, b.text, resultText (Tlb.merge (a.op LEFT) (b.op RIGHT))]
  | .words a =>
    let w := Tlb.words (a.op LEFT)
    " ".intercalate ["words", a.text, bit w.vmFlush, bit w.asidFlush, toString w.pages.length,
      hex64 (fnv1a64 w.pages)]

/-- Cases start on line 2, after the header. -/
def firstLine : Nat := 2

def lines (_ : Unit) : Array String :=
  #[header "tlbops" seed] ++ cases.map caseLine

def opText : TlbOp → List String
  | .pages p => s!"pages ({p.length}):" :: p.map (fun v => "  " ++ hex64 v)
  | op => [resultText op]

def dump (id : String) : Except String String := do
  let some line := id.toNat? | throw s!"tlbops.txt: case ids are line numbers, not {id}"
  let some c := if line < firstLine then none else cases[line - firstLine]?
    | throw s!"tlbops.txt: no case on line {line}"
  let body := match c with
    | .merge a b =>
      ["left:"] ++ opText (a.op LEFT) ++ ["right:"] ++ opText (b.op RIGHT) ++ ["merge:"] ++
        opText (Tlb.merge (a.op LEFT) (b.op RIGHT))
    | .words a =>
      let w := Tlb.words (a.op LEFT)
      ["op:"] ++ opText (a.op LEFT) ++
        [s!"vm_flush {bit w.vmFlush} asid_flush {bit w.asidFlush} tlbi_count {w.pages.length}"] ++
        w.pages.map (fun v => "  " ++ hex64 v)
  return "\n".intercalate (s!"tlbops.txt line {line}" :: body)

end Wall.Vectors.TlbOps

namespace Wall.Vectors

def tlbops : VectorFile :=
  { name := "tlbops.txt", lines := TlbOps.lines, dump := TlbOps.dump }

end Wall.Vectors
