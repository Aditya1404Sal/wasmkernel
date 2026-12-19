-- SPDX-License-Identifier: MIT
-- Copyright (C) 2026 unkernel contributors

import WallVectors.Leaf

/-!
`walk.txt`: a small memory, a root table and an address per case, with what the model's `leaf_entry`
and `walk` give, and where kwemu's walk ends.
-/

namespace Wall.Vectors.Walk

open Wall Wall.Vectors

/-- The seed: "walk" in ASCII. -/
def seed : Word := 0x77616c6b

/-- A memory as its nonzero 8-aligned words, by address. -/
abbrev Words := List (Word × Word)

def wordsAt (ws : Words) (a : Word) : Word :=
  ((ws.find? (·.1 == a)).map (·.2)).getD 0

/-- The byte at address `a`. -/
def byteAt (ws : Words) (a : Word) : Word :=
  (wordsAt ws (a &&& ~~~7) >>> (8 * (a &&& 7).toNat)) &&& 0xff

/-- The little-endian word at byte address `a`, any alignment: what kwemu's load reads. -/
def wordAt (ws : Words) (a : Word) : Word :=
  (List.range 8).foldl (init := 0) fun w i => w ||| (byteAt ws (a + BitVec.ofNat 64 i) <<< (8 * i))

/-- Writes word `v` at 8-aligned `a`. -/
def put (ws : Words) (a v : Word) : Words :=
  (a, v) :: ws.filter (·.1 != a)

/-- The words in address order, zeros left out. -/
def canonical (ws : Words) : Words :=
  (ws.filter (·.2 != 0)).mergeSort fun x y => x.1 ≤ y.1

structure Case where
  name : String
  len : Word
  pgd : Word
  va : Word
  words : Words

def mem (c : Case) : Word → Option Word := memOf c.len (wordAt c.words)

/-! Named cases: one per way `leaf_entry` refuses, and a leaf it finds. -/

def pte (pa flags : Word) : Word := ((pa >>> 12) <<< 10) ||| flags ||| Lane.Pte.V

/-- Indices 1, 2, 3, 4 at levels 3 to 0. -/
def foundVa : Word := (1 <<< 39) ||| (2 <<< 30) ||| (3 <<< 21) ||| (4 <<< 12)

/-- The root at page 0, tables in pages 1 to 3, and the leaf: page 0, V R W U A D. -/
def found : Words :=
  [(0x8, pte 0x1000 0), (0x1010, pte 0x2000 0), (0x2018, pte 0x3000 0), (0x3020, pte 0 0xd6)]

def named : List Case :=
  [{ name := "found", len := 0x4000, pgd := 0, va := foundVa, words := found },
   { name := "va-high", len := 0x4000, pgd := 0, va := foundVa ||| (1 <<< 48), words := found },
   -- Index 2 at the root: kwemu reads pgd + 16, which wraps to 8.
   { name := "root-wraps", len := 0x4000, pgd := 0xffff_ffff_ffff_fff8,
     va := foundVa + (1 <<< 39), words := found },
   -- The root entry at byte 12: kwemu's unaligned load reads it.
   { name := "root-unaligned", len := 0x4000, pgd := 4, va := foundVa,
     words := put found 0x8 (pte 0x1000 0 <<< 32) },
   { name := "table-outside", len := 0x4000, pgd := 0, va := foundVa,
     words := put found 0x1010 (pte 0x10000 0) },
   { name := "invalid-above", len := 0x4000, pgd := 0, va := foundVa,
     words := put found 0x2018 (pte 0x3000 0 &&& ~~~Lane.Pte.V) },
   { name := "leaf-above", len := 0x4000, pgd := 0, va := foundVa,
     words := put found 0x1010 (pte 0x2000 Lane.Pte.R) },
   -- The level-1 entry points the leaf table past the end: the load after the loop refuses.
   { name := "leaf-table-outside", len := 0x4000, pgd := 0, va := foundVa,
     words := put found 0x2018 (pte 0x10000 0) },
   -- Bit 47 set: root index 257, a user address both walks accept.
   { name := "va-bit47", len := 0x4000, pgd := 0, va := foundVa ||| (1 <<< 47),
     words := put found 0x808 (pte 0x1000 0) },
   -- The last page below 2^48: index 511 at every level, the leaf in the memory's last word.
   { name := "va-max", len := 0x4000, pgd := 0, va := (1 <<< 48) - 4096,
     words := [(0xff8, pte 0x1000 0), (0x1ff8, pte 0x2000 0), (0x2ff8, pte 0x3000 0),
       (0x3ff8, pte 0 0xd6)] },
   { name := "va-2p48", len := 0x4000, pgd := 0, va := 1 <<< 48, words := found }]

/-! Random cases. -/

def randomCases : Nat := 2000

/-- An address: below 2^47, from 2^47 up to 2^48, at 2^48 or above, or any 64 bits. -/
def randomVa : StateM Word Word := do
  let k := (← rand).toNat % 8
  let d ← rand
  return if k < 5 then d &&& ((1 <<< 47) - 1)
    else if k == 5 then (1 <<< 47) ||| (d &&& ((1 <<< 47) - 1))
    else if k == 6 then (1 <<< 48) ||| d
    else d

/-- A root table: a page inside the memory, a page past its end, or any 64 bits. -/
def randomPgd (pages : Word) : StateM Word Word := do
  let k := (← rand).toNat % 8
  let d ← rand
  return if k < 6 then (d % pages) <<< 12 else if k == 6 then (pages + d % 16) <<< 12 else d

/-- An entry above the last level: a table inside or outside, invalid, a leaf (no huge pages), or
any 64 bits. Bits both walks ignore in a table entry are random. -/
def randomUpper (pages : Word) : StateM Word Word := do
  let k := (← rand).toNat % 16
  let d ← rand
  let d2 ← rand
  let ignored := d2 &&& 0xffc0_0000_0000_03f0
  return if k < 10 then pte ((d % pages) <<< 12) ignored
    else if k == 10 then pte ((pages + d % 64) <<< 12) ignored
    else if k < 13 then d &&& ~~~Lane.Pte.V
    else if k < 15 then d ||| Lane.Pte.V ||| ((1 + d2 % 7) <<< 1)
    else d

/-- A last-level entry: a page inside with random flags, a page outside, invalid, or any 64 bits. -/
def randomLeaf (pages : Word) : StateM Word Word := do
  let k := (← rand).toNat % 16
  let d ← rand
  let d2 ← rand
  return if k < 12 then pte ((d % pages) <<< 12) (d2 &&& 0xfe)
    else if k < 14 then pte ((pages + d % 64) <<< 12) (d2 &&& 0xfe)
    else if k == 14 then d &&& ~~~Lane.Pte.V
    else d

/-- A memory of 16 to 64 KiB with up to two random words, then one entry per level along `va`'s
walk from `pgd`, as long as the entry's address lies inside. -/
def randomCase : StateM Word Case := do
  let pages : Word := 4 * (1 + (← rand) % 4)
  let len := pages <<< 12
  let va ← randomVa
  let pgd ← randomPgd pages
  let mut ws : Words := []
  for _ in List.range ((← rand).toNat % 3) do
    let a := ((← rand) % (len >>> 3)) <<< 3
    ws := put ws a (← rand)
  let mut table := pgd
  for level in [3, 2, 1, 0] do
    let a := table + Lane.index va level * 8
    let e ← if level == 0 then randomLeaf pages else randomUpper pages
    if a &&& 7 == 0 && a.toNat + 8 ≤ len.toNat then
      ws := put ws a e
    table := Lane.ptePa e
  return { name := "random", len, pgd, va, words := ws }

def random : List Case :=
  Id.run (((List.range randomCases).mapM fun _ => randomCase).run' seed)

def cases : Array Case := (named ++ random).toArray

def entryText : Option (Word × Word) → String
  | none => "none"
  | some (t, e) => hex64 t ++ "/" ++ hex64 e

def kwemuText : Kwemu.Walk → String
  | .leaf e => hex64 e
  | .fault => "fault"
  | .trap => "trap"

/-- `walk <case> <len> <pgd> <va> <n> <a1> <w1> ... <an> <wn> <leaf_entry> <walk> <kwemu>`. -/
def caseLine (c : Case) : String :=
  let ws := canonical c.words
  " ".intercalate (["walk", c.name, hex64 c.len, hex64 c.pgd, hex64 c.va, toString ws.length] ++
    ws.flatMap (fun (a, v) => [hex64 a, hex64 v]) ++
    [entryText (Lane.leafEntry (mem c) c.pgd c.va), Leaf.walkText (Lane.walk (mem c) c.len c.pgd c.va),
     kwemuText (Kwemu.walk (mem c) c.pgd c.va)])

/-- Cases start on line 2, after the header. -/
def firstLine : Nat := 2

def lines (_ : Unit) : Array String :=
  #[header "walk" seed] ++ cases.map caseLine

def dump (id : String) : Except String String := do
  let some line := id.toNat? | throw s!"walk.txt: case ids are line numbers, not {id}"
  let some c := if line < firstLine then none else cases[line - firstLine]?
    | throw s!"walk.txt: no case on line {line}"
  let ws := canonical c.words
  let reads := Id.run do
    let mut out := #[]
    let mut table := c.pgd
    for level in [3, 2, 1, 0] do
      let i := Lane.index c.va level
      let a := table + i * 8
      let e := mem c a
      out := out.push
        s!"level {level}: table {hex64 table} index {i.toNat} reads {hex64 a}: {(e.map hex64).getD "outside"}"
      table := Lane.ptePa (e.getD 0)
    return out.toList
  return "\n".intercalate ([
    s!"walk.txt line {line}: case {c.name}",
    s!"len {hex64 c.len} pgd {hex64 c.pgd} va {hex64 c.va}",
    s!"words ({ws.length}):"] ++ ws.map (fun (a, v) => s!"  {hex64 a} {hex64 v}") ++
    ["kwemu's reads, unaligned and wrapping:"] ++ reads.map ("  " ++ ·) ++ [
    s!"leaf_entry {entryText (Lane.leafEntry (mem c) c.pgd c.va)}",
    s!"walk {Leaf.walkText (Lane.walk (mem c) c.len c.pgd c.va)}",
    s!"kwemu {kwemuText (Kwemu.walk (mem c) c.pgd c.va)}"])

end Wall.Vectors.Walk

namespace Wall.Vectors

def walk : VectorFile :=
  { name := "walk.txt", lines := Walk.lines, dump := Walk.dump }

end Wall.Vectors
