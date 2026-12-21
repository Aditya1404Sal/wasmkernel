-- SPDX-License-Identifier: MIT
-- Copyright (C) 2026 unkernel contributors

import Wall.Basic

/-!
The ring state word of ring mode, exactly: `IDLE`, `POSTED`, `ANSWERED`, `WITHDRAWN`, `Actor`,
`Move`, `step` and `contended` in `crates/wasmkernel-lane/src/ring.rs`. The word lives in the CPU's
data page (`DataPage::ring_state` in `layout.rs`); the vCPU side (the stub, or the ring thread for
an exit the stub could not post) and the CPU's kernel thread move it, each only as `step` allows.
`ring.txt` checks `step` and `contended` against the Rust code for the four states and two unknown
words.
-/

namespace Wall.Ring

open Wall

/-- The word's values (`ring.rs`): nothing posted, an event posted, its answer given, the event
withdrawn back to exit mode. -/
def IDLE : Word := 0
def POSTED : Word := 1
def ANSWERED : Word := 2
def WITHDRAWN : Word := 3

/-- Who moves the word: the vCPU side or the CPU's kernel thread. -/
inductive Actor
  | vcpu
  | kernel
  deriving DecidableEq, Repr

/-- A move of the word. -/
inductive Move
  /-- The vCPU side hands an event over. -/
  | post
  /-- The kernel thread lets the vCPU go on. -/
  | answer
  /-- A posted event goes back to exit mode: the spin budget ran out, or a recall. -/
  | withdraw
  /-- The vCPU side takes an answer and runs. -/
  | take
  /-- The kernel thread takes back a withdrawn event, once the ring vCPU stopped. -/
  | reclaim
  /-- The kernel thread hands a stopped ring vCPU the CPU. -/
  | hand
  deriving DecidableEq, Repr

/-- `step`: the word after `a` makes `m` from `w`, or `none` when it may not; any word that is not
one of the four values moves nowhere. -/
def step (w : Word) (a : Actor) (m : Move) : Option Word :=
  match a, m with
  | .vcpu, .post => if w = IDLE then some POSTED else none
  | .kernel, .hand => if w = IDLE then some ANSWERED else none
  | .kernel, .answer => if w = POSTED then some ANSWERED else none
  | _, .withdraw => if w = POSTED then some WITHDRAWN else none
  | .vcpu, .take => if w = ANSWERED then some IDLE else none
  | .kernel, .reclaim => if w = WITHDRAWN then some IDLE else none
  | _, _ => none

/-- `contended`: a move out of `w` must be a compare-and-swap, since both sides may move it at
once. -/
def contended (w : Word) : Bool := w == POSTED

end Wall.Ring

namespace Wall

open Ring

/-- The ring word's protocol. For every 64-bit word, actor and move, `Ring.step` gives a word
exactly for the seven transitions of `ring.rs`: the vCPU side posts from `IDLE`; the kernel thread
hands a stopped ring vCPU the CPU from `IDLE`; the kernel thread answers a post; either side
withdraws it; the vCPU side takes an answer; the kernel thread reclaims a withdrawn event. Every
other word, the unknown ones included, moves nowhere. Only `POSTED` is contended. After an
answer no withdraw moves the word, and after a withdraw neither an answer nor a take does: an
event is run or sent back to exit mode, never both. -/
theorem ring_protocol :
    (∀ w a m w', Ring.step w a m = some w' ↔
      (w = IDLE ∧ a = .vcpu ∧ m = .post ∧ w' = POSTED) ∨
      (w = IDLE ∧ a = .kernel ∧ m = .hand ∧ w' = ANSWERED) ∨
      (w = POSTED ∧ a = .kernel ∧ m = .answer ∧ w' = ANSWERED) ∨
      (w = POSTED ∧ m = .withdraw ∧ w' = WITHDRAWN) ∨
      (w = ANSWERED ∧ a = .vcpu ∧ m = .take ∧ w' = IDLE) ∨
      (w = WITHDRAWN ∧ a = .kernel ∧ m = .reclaim ∧ w' = IDLE)) ∧
    (∀ w, Ring.contended w = true ↔ w = POSTED) ∧
    (∀ w w' a, Ring.step w .kernel .answer = some w' → Ring.step w' a .withdraw = none) ∧
    (∀ w w' a b, Ring.step w a .withdraw = some w' →
      Ring.step w' b .answer = none ∧ Ring.step w' b .take = none) := by
  refine ⟨fun w a m w' => ?_, fun w => by simp [Ring.contended], ?_, ?_⟩
  · cases a <;> cases m <;> by_cases h : w = IDLE <;> by_cases h1 : w = POSTED <;>
      by_cases h2 : w = ANSWERED <;> by_cases h3 : w = WITHDRAWN <;>
      simp_all [Ring.step, IDLE, POSTED, ANSWERED, WITHDRAWN] <;> constructor <;> intro h <;>
      first | (subst_vars; decide) | omega | (rcases h with h | h <;> simp_all) | skip
  · intro w w' a h
    simp only [Ring.step] at h
    split at h
    · cases h
      cases a <;> simp [Ring.step, ANSWERED, POSTED]
    · cases h
  · intro w w' a b h
    have hw' : w' = WITHDRAWN := by
      cases a <;> simp only [Ring.step] at h <;> split at h <;> first | (cases h; rfl) | cases h
    subst hw'
    cases b <;> simp [Ring.step, WITHDRAWN, POSTED, ANSWERED]

/-- The kernel thread answers a post; the vCPU side's withdraw then finds no move, and its take
does. -/
example : Ring.step POSTED .kernel .answer = some ANSWERED ∧
    Ring.step ANSWERED .vcpu .withdraw = none ∧ Ring.step ANSWERED .vcpu .take = some IDLE := by
  decide

end Wall
