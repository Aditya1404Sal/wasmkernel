-- SPDX-License-Identifier: MIT
-- Copyright (C) 2026 unkernel contributors

import WallVectors.Basic
import Wall.Ring

/-!
`ring.txt`: the ring word's `step` for every move of each actor from the four states and two unknown
words, and `contended` for each of those words.
-/

namespace Wall.Vectors.Ring

open Wall Wall.Vectors Wall.Ring

/-- No random cases: every case is enumerated. -/
def seed : Word := 0

/-- The four states, then two words that are none of them: 4 and 2^64 - 1. -/
def words : List Word := [IDLE, POSTED, ANSWERED, WITHDRAWN, 4, BitVec.allOnes 64]

def actors : List Actor := [.vcpu, .kernel]

def moves : List Move := [.post, .answer, .withdraw, .take, .reclaim, .hand]

def actorText : Actor → String
  | .vcpu => "vcpu"
  | .kernel => "kernel"

def moveText : Move → String
  | .post => "post"
  | .answer => "answer"
  | .withdraw => "withdraw"
  | .take => "take"
  | .reclaim => "reclaim"
  | .hand => "hand"

inductive Case
  | step (w : Word) (a : Actor) (m : Move)
  | contended (w : Word)

/-- The steps, the word the outer loop, then the actor, then the move; then `contended` per word. -/
def cases : Array Case :=
  (words.flatMap (fun w => actors.flatMap fun a => moves.map (Case.step w a)) ++
    words.map Case.contended).toArray

def bit (b : Bool) : String := if b then "1" else "0"

def resultText : Option Word → String
  | none => "none"
  | some w => hex64 w

/-- `step <word> <actor> <move> <result|none>`, `contended <word> <0|1>`. -/
def caseLine : Case → String
  | .step w a m =>
    " ".intercalate ["step", hex64 w, actorText a, moveText m, resultText (Ring.step w a m)]
  | .contended w => " ".intercalate ["contended", hex64 w, bit (Ring.contended w)]

/-- Cases start on line 2, after the header. -/
def firstLine : Nat := 2

def lines (_ : Unit) : Array String :=
  #[header "ring" seed] ++ cases.map caseLine

def dump (id : String) : Except String String := do
  let some line := id.toNat? | throw s!"ring.txt: case ids are line numbers, not {id}"
  let some c := if line < firstLine then none else cases[line - firstLine]?
    | throw s!"ring.txt: no case on line {line}"
  return s!"ring.txt line {line}: {caseLine c}"

end Wall.Vectors.Ring

namespace Wall.Vectors

def ring : VectorFile :=
  { name := "ring.txt", lines := Ring.lines, dump := Ring.dump }

end Wall.Vectors
