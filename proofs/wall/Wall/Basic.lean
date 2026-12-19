-- SPDX-License-Identifier: MIT
-- Copyright (C) 2026 unkernel contributors

/-!
Words, the FNV-1a 64 hash and the SplitMix64 generator, shared by the model and the vector writer.
-/

namespace Wall

/-- A 64-bit machine word. -/
abbrev Word := BitVec 64

/-- FNV-1a 64 over each word's 8 bytes in little-endian order, first word first. -/
def fnv1a64 (ws : List Word) : Word :=
  ws.foldl (init := (0xcbf29ce484222325 : Word)) fun (h w : Word) =>
    (List.range 8).foldl (init := h) fun (h : Word) (i : Nat) =>
      (h ^^^ ((w >>> (8 * i)) &&& 0xff)) * 0x100000001b3

namespace SplitMix64

/-- One step from state `s`: the next state and the output word. -/
def next (s : Word) : Word × Word :=
  let s := s + 0x9e3779b97f4a7c15
  let z := (s ^^^ (s >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  (s, z ^^^ (z >>> 31))

end SplitMix64

-- The reference outputs of SplitMix64 from seed 0.
#guard (SplitMix64.next 0).2 == 0xe220a8397b1dcdaf
#guard (SplitMix64.next (SplitMix64.next 0).1).2 == 0x6e789e6aa1b965f4
-- FNV-1a of no bytes is the offset basis.
#guard fnv1a64 [] == 0xcbf29ce484222325

end Wall
