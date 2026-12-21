-- SPDX-License-Identifier: MIT
-- Copyright (C) 2026 unkernel contributors

import WallVectors.Leaf
import Wall.Shadow

/-!
`traces.txt`: sequences of shadow operations (fill, a write of the kernel's tables, clear range,
clear all, take pending, take batched) run on the exact model of the shadow pool, with what each
operation returns and a hash of every pool word after it, and before each fill whether it would
re-level the pool (`would_relevel`). Seeded random traces over small pools and changing kernel
tables, and one trace made by hand for each path of the pool.
-/

namespace Wall.Vectors.Traces

open Wall Wall.Vectors

/-- The seed: "trac" in ASCII. -/
def seed : Word := 0x74726163

/-! FNV-1a 64 on machine integers: the function `Wall.fnv1a64` computes, fast enough to hash a
whole pool after every operation. -/

def fnvBasis : UInt64 := 0xcbf29ce484222325
def fnvPrime : UInt64 := 0x100000001b3

/-- Eight steps over a zero byte multiply by the prime eight times. -/
def fnvPrime8 : UInt64 := (List.range 8).foldl (fun p _ => p * fnvPrime) 1

def fnvWord (h x : UInt64) : UInt64 :=
  if x == 0 then h * fnvPrime8
  else (List.range 8).foldl (init := h) fun h i =>
    (h ^^^ ((x >>> (8 * i).toUInt64) &&& 0xff)) * fnvPrime

def fnvArray (h : UInt64) (ws : Array Word) : UInt64 :=
  ws.foldl (init := h) fun h w => fnvWord h w.toNat.toUInt64

def toWord (h : UInt64) : Word := BitVec.ofNat 64 h.toNat

/-- FNV-1a 64 over every pool word, page 0 first. -/
def poolHash (s : Shadow.State) : Word :=
  toWord (s.pool.foldl fnvArray fnvBasis)

#guard toWord (fnvArray fnvBasis #[0, 1, 0, 0xffffffffffffffff, 0x8000000000000000, 0x1234]) ==
  fnv1a64 [0, 1, 0, 0xffffffffffffffff, 0x8000000000000000, 0x1234]
#guard toWord (fnvArray fnvBasis #[]) == fnv1a64 []

/-! The memory. -/

namespace Pte
def V : Word := Lane.Pte.V
def R : Word := Lane.Pte.R
def W : Word := Lane.Pte.W
def X : Word := Lane.Pte.X
def U : Word := Lane.Pte.U
def G : Word := 1 <<< 5
def A : Word := Lane.Pte.A
def D : Word := Lane.Pte.D
def UA : Word := U ||| A
end Pte

/-- The word at 8-aligned address `a` of a zone page: page `p` holds tables of level `p % 4`;
above the last level mostly table entries to a page of the level below, at it mostly leaves inside
the memory; and some of every broken kind: a table of the wrong level, a leaf above the last
level, a table outside the memory or in the pool's IPA range, a leaf at or past the memory's end
or in the pool's IPA range, a table entry at the last level, V clear, raw bits, zero. One
SplitMix64 output `z` from `memSeed ^ (a >> 3)` decides: its low 4 bits the kind, the rest `r`
the fields. -/
def zoneWord (memSeed len poolIpa : Word) (groups pages : Nat) (a : Word) : Word :=
  open Pte in
  let pte (page flags : Word) : Word := (page <<< 10) ||| flags
  let z := (SplitMix64.next (memSeed ^^^ (a >>> 3))).2
  let k := (z &&& 15).toNat
  let r := z >>> 4
  let high := (z >>> 54) <<< 54
  let level := (a >>> 12) % 4
  let g : Word := BitVec.ofNat 64 groups
  let lenPages := len >>> 12
  let poolPage := (poolIpa >>> 12) + r % BitVec.ofNat 64 pages
  if level != 0 then
    if k ≤ 8 then pte (4 * (r % g) + level - 1) (V ||| (r &&& 0xf0) ||| high)
    else if k == 9 then pte (r % (4 * g)) V
    else if k == 10 then pte (r % lenPages) (V ||| R ||| UA ||| (r &&& (W ||| X ||| D)))
    else if k == 11 then pte (lenPages + r % 16) V
    else if k == 12 then pte poolPage V
    else if k == 13 then z &&& ~~~V
    else if k == 14 then z
    else 0
  else
    let rights := (r >>> 20) &&& (R ||| W ||| X ||| G ||| D)
    let ua := if (r >>> 30) % 8 != 0 then UA else (r >>> 33) &&& UA
    let high := if (r >>> 36) % 16 == 0 then high else 0
    if k ≤ 9 then pte (r % lenPages) (V ||| rights ||| ua ||| high)
    else if k == 10 then pte (lenPages - 1 + r % 3) (V ||| rights ||| UA)
    else if k == 11 then pte poolPage (V ||| R ||| UA ||| ((r >>> 20) &&& (W ||| X ||| D)))
    else if k == 12 then pte (r % (4 * g)) V
    else if k == 13 then z &&& ~~~V
    else if k == 14 then z
    else 0

/-- A trace's memory of `len` bytes: the zone (its first pages) holds the kernel's tables, the
other words are zero until a write. -/
structure Mem where
  len : Word
  zone : Array Word
  extra : List (Word × Word)

/-- The word at 8-aligned address `a`; the lane reads only aligned words (`Lane.load`). -/
def Mem.wordAt (m : Mem) (a : Word) : Word :=
  if a.toNat < m.zone.size * 8 then (m.zone[a.toNat / 8]?).getD 0
  else ((m.extra.find? (·.1 == a)).map (·.2)).getD 0

/-- The memory as the model reads it. -/
def Mem.read (m : Mem) : Word → Option Word := memOf m.len m.wordAt

/-- Writes word `w` at 8-aligned `pa` inside the memory. -/
def Mem.write (m : Mem) (pa w : Word) : Mem :=
  if pa.toNat < m.zone.size * 8 then { m with zone := m.zone.setIfInBounds (pa.toNat / 8) w }
  else { m with extra := (pa, w) :: m.extra.filter (·.1 != pa) }

/-- A trace's set-up: the pool, the memory and the kernel's root table. -/
structure Params where
  name : String
  pages : Nat
  poolIpa : Word
  len : Word
  pgd : Word
  groups : Nat
  memSeed : Word

def Params.zone (p : Params) : Array Word :=
  Array.ofFn (n := 4 * p.groups * 512) fun k =>
    zoneWord p.memSeed p.len p.poolIpa p.groups p.pages (BitVec.ofNat 64 (k.val * 8))

/-- One operation of a trace, with the tag that says what it was made for. -/
inductive Op
  | fill (tag : String) (va : Word) (a : Access)
  | write (tag : String) (pa w : Word)
  | clear (tag : String) (s e : Word)
  | clearAll
  | pending
  | batched

/-! Running a trace on the model. -/

def fillText : Shadow.Fill → String
  | .mapped true => "mapped/x"
  | .mapped false => "mapped/-"
  | .upgraded va => "upgraded/" ++ hex64 va
  | .fault a => "fault/" ++ Leaf.accessText a
  | .relevelled => "relevelled"

def tlbText : TlbOp → String
  | .none => "none"
  | .asid => "asid"
  | .vm => "vm"
  | .pages p => "pages/" ++ ",".intercalate (p.map hex64)

structure Run where
  p : Params
  mem : Mem
  st : Shadow.State
  /-- The pool's hash after the last operation. -/
  hash : Word
  /-- The addresses fills mapped, oldest first. -/
  hot : Array Word
  lines : Array String
  ops : Array Op

def Run.start (id : Nat) (p : Params) : Run :=
  let zone := p.zone
  let st := Shadow.new p.pages p.poolIpa
  let h := poolHash st
  let line := " ".intercalate ["trace", toString id, p.name, toString p.pages, hex64 p.poolIpa,
    hex64 p.len, hex64 p.pgd, toString p.groups, hex64 p.memSeed,
    hex64 (toWord (fnvArray fnvBasis zone)), hex64 h]
  { p, mem := ⟨p.len, zone, []⟩, st, hash := h, hot := #[], lines := #[line], ops := #[] }

/-- The hash field after an operation: `-` when the pool's hash did not change. -/
def Run.hashField (r : Run) : Run × String :=
  let h := poolHash r.st
  ({ r with hash := h }, if h == r.hash then "-" else hex64 h)

/-- What a fill does to the pool before it maps: `drop` if it drops the tree for room; `relevel` if
it re-levels the pool and stops (`leaf_table`'s two paths); else nothing. -/
def poolPath (r : Run) (va : Word) (a : Access) : Option String :=
  match Lane.leafEntry r.mem.read r.p.pgd va with
  | none => none
  | some (_, e) =>
    let w := Lane.kernelLeaf r.p.len e
    if ((Lane.leafAttr w).filter fun _ => w.allows a).isNone then none
    else if r.st.fits (r.st.missing va) then none
    else
      let drop := r.st.free.all (·.isEmpty)
      let s := if drop then { (Shadow.clearAll r.st).1 with dropped := true } else r.st
      if !s.fits (s.missing va) then some "relevel" else if drop then some "drop" else none

/-- Runs one operation on the model and writes its line. -/
def Run.exec (r : Run) (op : Op) : Run :=
  let r := { r with ops := r.ops.push op }
  match op with
  | .fill tag va a =>
    let tag := (poolPath r va a).getD tag
    let relevel := if r.st.wouldRelevel va then "1" else "0"
    let (st, f) := Shadow.fill r.mem.read r.p.len r.p.pgd va a r.st
    let (r, h) := { r with st }.hashField
    let hot := match f with
      | .fault _ | .relevelled => r.hot
      | _ => r.hot.push va
    let line := " ".intercalate ["fill", tag, hex64 va, Leaf.accessText a, relevel, fillText f, h]
    { r with hot := hot, lines := r.lines.push line }
  | .write tag pa w =>
    { r with mem := r.mem.write pa w,
             lines := r.lines.push (" ".intercalate ["write", tag, hex64 pa, hex64 w]) }
  | .clear tag s e =>
    let (st, t) := Shadow.clearRange s e r.st
    let (r, h) := { r with st }.hashField
    { r with lines := r.lines.push (" ".intercalate ["clear", tag, hex64 s, hex64 e, tlbText t, h]) }
  | .clearAll =>
    let (st, t) := Shadow.clearAll r.st
    let (r, h) := { r with st }.hashField
    { r with lines := r.lines.push (" ".intercalate ["clearall", "-", tlbText t, h]) }
  | .pending =>
    let (st, t) := Shadow.takePending r.st
    let (r, h) := { r with st }.hashField
    { r with lines := r.lines.push (" ".intercalate ["pending", "-", tlbText t, h]) }
  | .batched =>
    let (st, n) := Shadow.takeBatched r.st
    let (r, h) := { r with st }.hashField
    { r with lines := r.lines.push (" ".intercalate ["batched", "-", toString n, h]) }

/-! The random traces. -/

def pick (n : Nat) : StateM Word Nat := do
  return (← rand).toNat % max n 1

def chance (num den : Nat) : StateM Word Bool := do
  return (← rand).toNat % den < num

/-- Entry `i` of the kernel table at `table`, as the lane reads it. -/
def entry (m : Mem) (table : Word) (i : Nat) : Option Word :=
  (Lane.checkedAdd table (BitVec.ofNat 64 (i * 8))).bind (Lane.load m.read)

def isTable (e : Word) : Bool :=
  e &&& Pte.V != 0 && e &&& (Pte.R ||| Pte.W ||| Pte.X) == 0

/-- A table entry to a page inside the memory. -/
def goodTable (len e : Word) : Bool :=
  isTable e && (Lane.ptePa e).toNat + 4096 ≤ len.toNat

/-- A table entry to a page at or past the memory's end: the next level's load fails. -/
def outsideTable (len e : Word) : Bool :=
  isTable e && len.toNat ≤ (Lane.ptePa e).toNat

/-- A table entry into the pool's IPA range. -/
def poolTable (p : Params) (e : Word) : Bool :=
  isTable e && p.poolIpa.toNat ≤ (Lane.ptePa e).toNat &&
    (Lane.ptePa e).toNat < p.poolIpa.toNat + p.pages * 4096

/-- An index of table `table` whose entry passes `ok`, or any index if none does. -/
def pickIndex (m : Mem) (table : Word) (ok : Word → Bool) : StateM Word Nat := do
  let cands := (List.range 512).filter fun i => (entry m table i).any ok
  if cands.isEmpty then pick 512 else return cands.getD (← pick cands.length) 0

/-- The index of `va` at `level`. -/
def idx (va : Word) (level : Nat) : Nat := (Lane.index va level).toNat

/-- A user address built by walking the kernel's tables from the root: at each level the index
`keep` gives, else one whose entry passes `ok level`. A level whose table cannot be read gets a
random index. -/
def walkVa (p : Params) (m : Mem) (keep : Nat → Option Nat) (ok : Nat → Word → Bool) :
    StateM Word Word := do
  let mut table : Option Word := some p.pgd
  let mut va : Word := 0
  for level in [3, 2, 1, 0] do
    let i ← match keep level, table with
      | some i, _ => pure i
      | none, some t => pickIndex m t (ok level)
      | none, none => pick 512
    va := va ||| (BitVec.ofNat 64 i <<< (12 + 9 * level))
    table := (table.bind fun t => entry m t i).map Lane.ptePa
  return va

def leafOk (len e : Word) : Bool :=
  match Lane.kernelLeaf len e with
  | .leaf .. => true
  | .fault => false

/-- The good walk: tables inside the memory, then a leaf the kernel allows something through. -/
def goodOk (p : Params) (level : Nat) (e : Word) : Bool :=
  if level == 0 then leafOk p.len e else goodTable p.len e

/-- An access through `va`: mostly one the kernel's tables allow. -/
def chooseAccess (r : Run) (va : Word) : StateM Word Access := do
  let w := Lane.walk r.mem.read r.p.len r.p.pgd va
  let allowed := [Access.read, .write, .exec].filter w.allows
  let all := [Access.read, .write, .exec]
  if !allowed.isEmpty && (← chance 3 4) then return allowed.getD (← pick allowed.length) .read
  else return all.getD (← pick 3) .read

/-- One of the last 24 addresses fills mapped. -/
def hotVa (r : Run) : StateM Word (Option Word) := do
  if r.hot.isEmpty then return none
  let n := min 24 r.hot.size
  return r.hot[r.hot.size - 1 - (← pick n)]?

def randomVa : StateM Word Word := do
  let d ← rand
  return if (← chance 1 2) then d &&& ((1 <<< 48) - 1) else d

/-- A fill: of a good walk, near a mapped address (sharing its tables down to a level), of a
mapped address again, through a table outside the memory or in the pool's IPA range, or of a
random address. -/
def fillOp (r : Run) : StateM Word Op := do
  let k ← pick 100
  let hot ← hotVa r
  let p := r.p
  let (tag, va) ← match hot with
    | some h =>
      if k < 30 then do
        -- Keep the indices above a level from 0 to 2, so the fill shares those tables.
        let s ← pick 3
        let va ← walkVa p r.mem (fun l => if l > s then some (idx h l) else none) (goodOk p)
        pure ("near", va)
      else if k < 42 then pure ("again", h)
      else if k < 55 then do pure ("path", ← walkVa p r.mem (fun _ => none) (goodOk p))
      else if k < 70 then do
        let t := 1 + (← pick 3)
        let va ← walkVa p r.mem (fun _ => none) fun l e =>
          if l > t then goodTable p.len e else if l == t then outsideTable p.len e else true
        pure ("outside", va)
      else if k < 80 then do
        let t := 1 + (← pick 3)
        let va ← walkVa p r.mem (fun _ => none) fun l e =>
          if l > t then goodTable p.len e else if l == t then poolTable p e else goodOk p l e
        pure ("pool", va)
      else if k < 88 then do pure ("random", ← randomVa)
      else do pure ("path", ← walkVa p r.mem (fun _ => none) (goodOk p))
    | none =>
      if k < 80 then do pure ("path", ← walkVa p r.mem (fun _ => none) (goodOk p))
      else do pure ("random", ← randomVa)
  -- Some fills come at an address inside the page, not at its start.
  let va ← if (← chance 1 4) then do pure (va ||| BitVec.ofNat 64 ((← pick 512) * 8)) else pure va
  return .fill tag va (← chooseAccess r va)

/-- The entries of `va`'s walk the lane reads: level, address and value, root first, while the
entries are tables. -/
def walkEntries (r : Run) (va : Word) : List (Nat × Word × Word) := Id.run do
  let mut out := []
  let mut table := r.p.pgd
  for level in [3, 2, 1, 0] do
    let some a := Lane.checkedAdd table (Lane.index va level * 8) | return out.reverse
    let some e := Lane.load r.mem.read a | return out.reverse
    out := (level, a, e) :: out
    if level == 0 || !isTable e then return out.reverse
    table := Lane.ptePa e
  return out.reverse

def pte (pa flags : Word) : Word := ((pa >>> 12) <<< 10) ||| flags ||| Pte.V

/-- A write of the kernel's tables on the walk of a mapped address: V cleared, a leaf made
dirty and writable, its rights flipped, remapped, a table pointed outside the memory, into the
pool's IPA range or at another zone page; or a random word of the zone. -/
def writeOp (r : Run) : StateM Word Op := do
  let p := r.p
  let lenPages := p.len.toNat / 4096
  let ents ← match (← hotVa r) with
    | some h => pure (walkEntries r h)
    | none => pure []
  let k ← pick 100
  let d ← rand
  let (level, a, e) := ents.getD (← pick ents.length) (0, 0, 0)
  if ents.isEmpty || 92 ≤ k then
    let words := 4 * p.groups * 512
    if words == 0 then return .write "random" p.pgd d
    return .write "random" (BitVec.ofNat 64 ((← pick words) * 8)) d
  else
    if k < 20 then return .write "unmap" a (e &&& ~~~Pte.V)
    if level == 0 then
      if k < 50 then return .write "dirty" a (e ||| Pte.R ||| Pte.W ||| Pte.D)
      if k < 70 then
        return .write "rights" a (e ^^^ (d &&& (Pte.R ||| Pte.W ||| Pte.X ||| Pte.U ||| Pte.D)))
      return .write "remap" a
        (pte (BitVec.ofNat 64 ((← pick lenPages) * 4096)) (Pte.UA ||| (d &&& (Pte.R ||| Pte.W ||| Pte.X ||| Pte.D))))
    if k < 45 then return .write "outside" a (pte (BitVec.ofNat 64 ((lenPages + (← pick 16)) * 4096)) 0)
    if k < 65 then
      return .write "pool" a (pte (p.poolIpa + BitVec.ofNat 64 ((← pick p.pages) * 4096)) 0)
    return .write "retarget" a (pte (BitVec.ofNat 64 ((← pick (max (4 * p.groups) 1)) * 4096)) 0)

def TOP : Word := 1 <<< 48

/-- A clear: around a mapped address (a page, a few pages, its 2 MiB), of every user address, an
empty range, from 2^48 up, from a user address past 2^48, or random. -/
def clearOp (r : Run) : StateM Word Op := do
  let h := (← hotVa r).getD ((← rand) &&& (TOP - 1))
  let k ← pick 100
  let d ← rand
  let page : Word := 4096
  if k < 22 then return .clear "page" h (h + page)
  if k < 40 then
    let lo := h - BitVec.ofNat 64 ((← pick 4) * 4096)
    return .clear "few" lo (lo + BitVec.ofNat 64 ((1 + (← pick 40)) * 4096))
  if k < 52 then
    let lo := h &&& ~~~((1 <<< 21) - 1 : Word)
    return .clear "group" lo (lo + (1 <<< 21))
  if k < 62 then return .clear "all" 0 (if (← chance 1 2) then TOP else BitVec.allOnes 64)
  if k < 72 then return .clear "empty" h (h - BitVec.ofNat 64 (← pick 2))
  if k < 80 then return .clear "high" (TOP + (d &&& 0xffff_f000)) (TOP + (d &&& 0xffff_f000) + page)
  if k < 90 then return .clear "past" h (if (← chance 1 2) then TOP + (d &&& 0xfff_ffff) else BitVec.allOnes 64)
  let s := d &&& (TOP - 1)
  return .clear "random" s (s + ((← rand) &&& 0x3ff_ffff))

def nextOp (r : Run) : StateM Word Op := do
  let k ← pick 100
  if k < 42 then fillOp r
  else if k < 58 then pure .pending
  else if k < 72 then writeOp r
  else if k < 86 then clearOp r
  else if k < 90 then pure .clearAll
  else if k < 95 then pure .batched
  else do
    -- A write fill of a mapped address, after the leaf may have become dirty.
    match (← hotVa r) with
    | some h => pure (.fill "again" h .write)
    | none => fillOp r

/-- How many random traces. -/
def randomTraces : Nat := 320

/-- A random trace: a pool of 5 to 64 pages (half of them at most 16, so drops and re-levels
come often), at the IPA a layout gives a CPU, inside the memory, or anywhere below 2^48; a memory
of 64 KiB to 4 MiB with 1 to 4 groups of four table pages; a root table in the zone or past the
memory's end; 20 to 200 operations. -/
def randomParams : StateM Word Params := do
  let pages ← if (← chance 1 2) then do pure (5 + (← pick 12)) else do pure (5 + (← pick 60))
  let lenPages := 16 + (← pick 1009)
  let groups := 1 + (← pick 4)
  let k ← pick 4
  let poolIpa : Word ←
    if k < 2 then do
      let cpus := 1 + (← pick Fence.MAX_VCPUS)
      pure (BitVec.ofNat 64 (Fence.poolSlot cpus (← pick cpus)).ipa)
    else if k == 2 then do pure (BitVec.ofNat 64 ((← pick lenPages) * 4096))
    else do pure (BitVec.ofNat 64 ((← pick (2 ^ 36 - pages)) * 4096))
  let pgd ← if (← chance 1 16) then do pure (BitVec.ofNat 64 ((lenPages + (← pick 4)) * 4096))
    else do pure (BitVec.ofNat 64 ((4 * (← pick groups) + 3) * 4096))
  return { name := "random", pages, poolIpa, len := BitVec.ofNat 64 (lenPages * 4096), pgd,
           groups, memSeed := (← rand) }

def randomTrace (id : Nat) : StateM Word Run := do
  let p ← randomParams
  let n := 20 + (← pick 181)
  let mut r := Run.start id p
  for _ in List.range n do
    r := r.exec (← nextOp r)
  return r

/-! The traces made by hand, one per path of the pool. Their memories have no zone: writes lay
the kernel's tables out first. -/

/-- The writes that map `va` to `leaf` through tables at `t2`, `t1` and `t0` below `pgd`. -/
def path (pgd va t2 t1 t0 leaf : Word) : List Op :=
  [.write "setup" (pgd + Lane.index va 3 * 8) (pte t2 0),
   .write "setup" (t2 + Lane.index va 2 * 8) (pte t1 0),
   .write "setup" (t1 + Lane.index va 1 * 8) (pte t0 0),
   .write "setup" (t0 + Lane.index va 0 * 8) leaf]

def page (n : Nat) : Word := BitVec.ofNat 64 (n * 4096)

def ro : Word := Pte.R ||| Pte.UA

def handParams (name : String) (pages lenPages : Nat) (poolIpa : Word) : Params :=
  { name, pages, poolIpa, len := page lenPages, pgd := page 1, groups := 0, memSeed := 0 }

/-- Drop for room: a pool of 5 pages holds one path; a fill in another root entry finds no free
page at any level and drops the tree. -/
def dropTrace : Params × List Op :=
  let va (k : Nat) : Word := (BitVec.ofNat 64 k <<< 39) ||| page k
  let setup := (List.range 3).flatMap fun k =>
    path (page 1) (va k) (page (2 + 3 * k)) (page (3 + 3 * k)) (page (4 + 3 * k)) (pte (page (12 + k)) ro)
  (handParams "drop" 5 16 (BitVec.ofNat 64 (Fence.poolSlot 1 0).ipa),
   setup ++ [.fill "plain" (va 0) .read, .pending, .fill "plain" (va 1) .read, .pending, .pending,
     .fill "plain" (va 2) .read, .fill "plain" (va 0) .read, .pending, .batched, .clearAll, .clearAll,
     .pending])

/-- Re-level: five leaf tables under one level-1 table fill a pool of 8 pages; after a clear of
everything, a second fill in a new root entry finds no free level-2 and level-1 page while leaf
tables are free, and re-levels the pool; the same fill maps after the flush of the VM is taken. -/
def relevelTrace : Params × List Op :=
  let near (k : Nat) : Word := (5 <<< 39) + (BitVec.ofNat 64 k <<< 21)
  let far (k : Nat) : Word := BitVec.ofNat 64 (6 + k) <<< 39
  let setupNear := (List.range 5).flatMap fun k =>
    path (page 1) (near k) (page 2) (page 3) (page (4 + k)) (pte (page (32 + k)) ro)
  let setupFar := (List.range 3).flatMap fun k =>
    path (page 1) (far k) (page (10 + 3 * k)) (page (11 + 3 * k)) (page (12 + 3 * k))
      (pte (page (40 + k)) ro)
  (handParams "relevel" 8 64 (BitVec.ofNat 64 (Fence.poolSlot 2 1).ipa),
   setupNear ++ setupFar ++
     (List.range 5).flatMap (fun k => [Op.fill "plain" (near k) .read, Op.pending]) ++
     [.clearAll, .fill "plain" (far 0) .read, .pending, .fill "plain" (far 1) .read, .pending,
      .pending, .fill "plain" (far 1) .read, .pending, .fill "plain" (near 0) .read,
      .fill "plain" (far 2) .exec, .fill "plain" (far 2) .read,
      .pending, .clear "all" 0 TOP])

/-- Upgrade: a leaf mapped read-only, a write fault while D is clear, the kernel sets D, and the
write fill changes the existing entry; then the kernel adds X and an exec fill upgrades again. -/
def upgradeTrace : Params × List Op :=
  let va : Word := 0x7f12_3456_7000
  let a := page 4 + Lane.index va 0 * 8
  let rw := Pte.R ||| Pte.W ||| Pte.UA
  (handParams "upgrade" 8 16 (BitVec.ofNat 64 (Fence.poolSlot 4 3).ipa),
   path (page 1) va (page 2) (page 3) (page 4) (pte (page 9) rw) ++
     [.fill "plain" va .read, .fill "plain" va .write, .write "dirty" a (pte (page 9) (rw ||| Pte.D)),
      .fill "plain" (va + 0x123) .write, .pending, .write "rights" a (pte (page 9) (rw ||| Pte.D ||| Pte.X)),
      .fill "plain" va .exec, .write "unmap" a 0, .fill "plain" va .read, .clear "page" va (va + 1),
      .fill "plain" va .read])

/-- fill_group: one leaf table with a group of 64 entries around the filled one: data leaves it
maps (read-only, read-write), and leaves it skips (exec, exec-only, no A, past the memory's end,
W without R, invalid), and data leaves in the groups before and after it, which stay unmapped. -/
def groupTrace : Params × List Op :=
  let base : Word := 0x40_0000_0000
  let va (j : Nat) : Word := base + BitVec.ofNat 64 (j * 4096)
  let t0 := page 4
  let leaf (j : Nat) (e : Word) : Op := .write "setup" (t0 + BitVec.ofNat 64 (j * 8)) e
  (handParams "group-exec" 8 32 (page 16),
   path (page 1) (va 70) (page 2) (page 3) t0 (pte (page 20) ro) ++
     [leaf 63 (pte (page 21) ro), leaf 64 (pte (page 22) ro),
      leaf 65 (pte (page 23) (ro ||| Pte.X)), leaf 66 (pte (page 24) (Pte.X ||| Pte.UA)),
      leaf 67 (pte (page 25) (ro ||| Pte.W ||| Pte.D)), leaf 68 (pte (page 26) (ro ||| Pte.W)),
      leaf 69 ((pte (page 27) ro) &&& ~~~Pte.V), leaf 71 (pte (page 28) (Pte.R ||| Pte.U)),
      leaf 72 (pte (page 32) ro), leaf 73 (pte (page 29) (Pte.W ||| Pte.UA)),
      leaf 127 (pte (page 30) ro), leaf 128 (pte (page 31) ro),
      .fill "plain" (va 70) .read, .batched, .fill "plain" (va 65) .exec, .batched,
      .fill "plain" (va 64) .read, .fill "plain" (va 66) .exec, .fill "plain" (va 128) .read,
      .batched, .pending])

/-- Clear of a whole tree: 32 leaves clear as 32 pages, 33 as one flush by ASID; a range that
runs past 2^48 clears the leaves below it; the same clear again finds nothing. -/
def clearTreeTrace : Params × List Op :=
  let base : Word := 0x10_0000_0000
  let va (j : Nat) : Word := base + BitVec.ofNat 64 (j * 4096)
  let far : Word := 0x7fff_ffff_f000
  let t0 := page 4
  let leaves := (List.range 40).map fun j =>
    Op.write "setup" (t0 + BitVec.ofNat 64 (j * 8)) (pte (page (16 + j)) ro)
  (handParams "clear-tree" 16 64 (BitVec.ofNat 64 (Fence.poolSlot 64 63).ipa),
   path (page 1) (va 0) (page 2) (page 3) t0 (pte (page 15) ro) ++ leaves.drop 1 ++
     path (page 1) far (page 5) (page 6) (page 7) (pte (page 60) ro) ++
     [.write "unmap" (t0 + 32 * 8) 0, .write "unmap" (t0 + 33 * 8) 0, .write "unmap" (t0 + 34 * 8) 0,
      .write "unmap" (t0 + 35 * 8) 0, .write "unmap" (t0 + 36 * 8) 0, .write "unmap" (t0 + 37 * 8) 0,
      .write "unmap" (t0 + 38 * 8) 0, .write "unmap" (t0 + 39 * 8) 0,
      .fill "plain" (va 0) .read, .batched, .clear "all" 0 TOP, .clear "all" 0 TOP,
      .write "setup" (t0 + 32 * 8) (pte (page 48) ro),
      .fill "plain" (va 0) .read, .batched, .clear "all" 0 TOP,
      .fill "plain" far .read, .clear "past" base (BitVec.allOnes 64),
      .clear "past" base (BitVec.allOnes 64), .clearAll, .pending])

/-- Clear of an empty tree: every clear and take on a new shadow, and after a clear of
everything, finds nothing. -/
def clearEmptyTrace : Params × List Op :=
  let va : Word := 0x5555_0000_0000
  (handParams "clear-empty" 6 16 (page 6),
   [.clear "all" 0 TOP, .clear "all" 0 (BitVec.allOnes 64), .clearAll, .pending, .batched,
    .clear "empty" va va, .clear "empty" va (va - 1), .clear "high" TOP (TOP + 4096)] ++
     path (page 1) va (page 2) (page 3) (page 4) (pte (page 9) ro) ++
     [.fill "plain" va .read, .clearAll, .clear "all" 0 TOP, .clearAll, .pending,
      .clear "page" va (va + 4096)])

def handTraces : List (Params × List Op) :=
  [dropTrace, relevelTrace, upgradeTrace, groupTrace, clearTreeTrace, clearEmptyTrace]

def handRun (id : Nat) (t : Params × List Op) : Run :=
  t.2.foldl Run.exec (Run.start id t.1)

/-- Every trace, ids from 1: the hand-made ones, then the random ones. -/
def runs : Array Run := Id.run do
  let hand := handTraces.zipIdx.map fun (t, i) => handRun (i + 1) t
  let random := ((List.range randomTraces).mapM fun i =>
    randomTrace (handTraces.length + i + 1)).run' seed
  return (hand ++ Id.run random).toArray

def lines (_ : Unit) : Array String :=
  #[header "traces" seed (format := 2)] ++ runs.flatMap (·.lines)

/-! `--dump`: a trace's operations, or the model's state after one. -/

def opLine (op : Op) : String :=
  match op with
  | .fill tag va a => s!"fill {tag} {hex64 va} {Leaf.accessText a}"
  | .write tag pa w => s!"write {tag} {hex64 pa} {hex64 w}"
  | .clear tag s e => s!"clear {tag} {hex64 s} {hex64 e}"
  | .clearAll => "clearall"
  | .pending => "pending"
  | .batched => "batched"

def listText (l : Array Nat) : String := "[" ++ ", ".intercalate (l.toList.map toString) ++ "]"

/-- The model's state: lists, flags, and every nonzero pool word. -/
def stateText (s : Shadow.State) : List String :=
  [s!"next {s.next} of {s.pages} pages, dropped {s.dropped}, relevelled {s.relevelled}, batched {s.batched}"] ++
  (List.range Shadow.LEVELS).map (fun l =>
    s!"level {l}: free {listText (s.free[l]?.getD #[])} used {listText (s.used[l]?.getD #[])}") ++
  (List.range s.pages).flatMap fun pg =>
    (List.range Shadow.ENTRIES).filterMap fun i =>
      let w := s.load pg i
      if w == 0 then none else some s!"  page {pg} entry {i}: {hex64 w}"

def dump (id : String) : Except String String := do
  let (t, k) := match id.splitOn ":" with
    | [t, k] => (t.toNat?, k.toNat?)
    | _ => (id.toNat?, none)
  let some t := t | throw s!"traces.txt: case ids are <trace> or <trace>:<op>, not {id}"
  let some r := runs[t - 1]? | throw s!"traces.txt: no trace {t}"
  match k with
  | none =>
    return "\n".intercalate (r.lines.toList.zipIdx.map fun (l, i) =>
      if i == 0 then l else s!"op {i}: {l}")
  | some k =>
    if k > r.ops.size then throw s!"traces.txt: trace {t} has {r.ops.size} operations"
    let r0 := Run.start t r.p
    let r1 := (r.ops.toList.take k).foldl Run.exec r0
    let words := r1.mem.extra.reverse.map fun (a, w) => s!"  {hex64 a}: {hex64 w}"
    return "\n".intercalate ([r.lines[0]!, s!"after op {k}: {(r.lines[k]?).getD "(start)"}"] ++
      stateText r1.st ++ [s!"words written outside the zone ({words.length}):"] ++ words)

end Wall.Vectors.Traces

namespace Wall.Vectors

def traces : VectorFile :=
  { name := "traces.txt", lines := Traces.lines, dump := Traces.dump }

end Wall.Vectors
