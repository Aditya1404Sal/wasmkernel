-- SPDX-License-Identifier: MIT
-- Copyright (C) 2026 unkernel contributors

import Wall.Lane
import Wall.Fence
import Wall.Tlb

/-!
The shadow pool, exactly: `Shadow` in `crates/wasmkernel-lane/src/shadow.rs` (`new`, `fill`,
`fill_group`, `clear_range`, `clear_all`, `take_pending`, `take_batched`, `would_relevel`, and the
pool's `leaf_table`, `missing`, `fits`, `relevel`, `alloc`, `child`, `table_desc`). Each function
makes the Rust code's choices in the same order: the free and used lists are `Vec`s (push and pop
at the end, `append` keeps the order), a page is taken from its level's free list before a page
with no level yet, and a fill short of tables drops the tree or re-levels the pool under the same
conditions.
`traces.txt` replays traces of these functions against the Rust code.

Not modelled: check mode's bookkeeping (`record_fills`, `note_fill`, `check_fills`, `compare`), which
writes no pool word, and the test knobs of the `test-hooks` feature (`widen_next`, `keep`).

The pool is a list of table pages of 512 words; page 0 is the root. The model's `new` starts with
every page zero, as the Rust test's pool buffer does; `Shadow::new` itself zeroes page 0 only, and
`alloc` zeroes every other page before its first use.
-/

namespace Wall.Shadow

open Wall

def ENTRIES : Nat := 512
/-- `ROOT`: kwemu numbers the root level 3 and the leaf table 0. -/
def ROOT : Nat := 3
/-- `LEVELS`: table levels below the root, each with its own free and used lists. -/
def LEVELS : Nat := 3
/-- `BATCH`: one fill also maps the eligible data leaves of its aligned group of 64. -/
def BATCH : Nat := 64
/-- `TLBI_PAGES`: pages flushed one by one; more become one flush by ASID. -/
def TLBI_PAGES : Nat := 32
/-- `VA_BITS`: user addresses lie below 2^48. -/
def VA_BITS : Nat := 48

/-- `Fill`: what a fill returns. -/
inductive Fill
  /-- A new entry; `exec` asks for icache maintenance. -/
  | mapped (exec : Bool)
  /-- An existing entry changed: TLBI VAE1IS for this page. -/
  | upgraded (va : Word)
  /-- The kernel's tables refuse the access. -/
  | fault (a : Access)
  /-- The pool was re-levelled and nothing else was written: the VM flush runs before any fill. -/
  | relevelled
  deriving DecidableEq, Repr

/-- `Leaf`: what `leaf_table` found for a fill. -/
inductive Leaf
  | table (page : Nat)
  /-- It re-levelled the pool and stopped. -/
  | relevelled
  /-- No page for a table. -/
  | full
  deriving DecidableEq, Repr

/-- `Shadow`: one vCPU's shadow tree over a pool of table pages. -/
structure State where
  /-- The pool's table pages, `pages` of them, each `ENTRIES` words; page 0 is the root. -/
  pool : Array (Array Word)
  /-- The IPA the hardware sees the pool at. -/
  poolIpa : Word
  pages : Nat
  /-- The first page with no level yet. -/
  next : Nat
  /-- The free and the used table pages of each level below the root (`LEVELS` lists each). -/
  free : Array (Array Nat)
  used : Array (Array Nat)
  /-- A fill dropped the tree for room: the stub owes a flush by ASID. -/
  dropped : Bool
  /-- A fill re-levelled the pool: the stub owes a flush of the whole VM. -/
  relevelled : Bool
  /-- Neighbours batch fills mapped since the last `takeBatched`. -/
  batched : Nat
  deriving Repr

namespace State

/-- `load`: entry `i` of table page `page`. -/
def load (s : State) (page i : Nat) : Word :=
  (s.pool[page]?.bind (·[i]?)).getD 0

/-- `store`: one 64-bit store into entry `i` of table page `page`. -/
def store (s : State) (page i : Nat) (v : Word) : State :=
  { s with pool := s.pool.modify page (·.setIfInBounds i v) }

/-- `zero`: every entry of table page `page` becomes 0. -/
def zero (s : State) (page : Nat) : State :=
  { s with pool := s.pool.setIfInBounds page (Array.replicate ENTRIES 0) }

/-- `child`: the table page a descriptor links, if it is a table descriptor into this pool. -/
def child (s : State) (d : Word) : Option Nat :=
  if d &&& Lane.TYPE != Lane.TYPE then none
  else if d &&& Lane.OA < s.poolIpa then none
  else
    let page := ((d &&& Lane.OA) - s.poolIpa).toNat / 4096
    if page != 0 && page < s.pages then some page else none

/-- `missing`: how many tables `va` lacks on its way to a leaf table. -/
def missing (s : State) (va : Word) : Nat :=
  go ROOT 0
where
  go : Nat → Nat → Nat
    | 0, _ => 0
    | l + 1, page =>
      match s.child (s.load page (Lane.index va (l + 1)).toNat) with
      | some c => go l c
      | none => l + 1

/-- `fits`: whether the pool has one table for each of the `n` lowest levels. -/
def fits (s : State) (n : Nat) : Bool :=
  ((s.free.toList.take n).filter (·.isEmpty)).length ≤ s.pages - s.next

/-- `relevel`: drops the tree and frees every page for any level. -/
def relevel (s : State) : State :=
  let s := s.zero 0
  { s with free := s.free.map fun _ => #[], used := s.used.map fun _ => #[], next := 1,
           relevelled := true }

/-- `alloc`: a zeroed table page of `level`: the last free one of that level, else the first page
with no level yet. -/
def alloc (s : State) (level : Nat) : State × Option Nat :=
  match s.free[level]? with
  | none => (s, none)
  | some fl =>
    let taken : Option (State × Nat) :=
      match fl.back? with
      | some p => some ({ s with free := s.free.setIfInBounds level fl.pop }, p)
      | none => if s.next < s.pages then some ({ s with next := s.next + 1 }, s.next) else none
    match taken with
    | none => (s, none)
    | some (s, p) => (({ s with used := s.used.modify level (·.push p) }).zero p, some p)

end State

/-- `Shadow::new`: an empty tree over a pool of `pages` table pages at IPA `poolIpa`. -/
def new (pages : Nat) (poolIpa : Word) : State :=
  { pool := Array.replicate pages (Array.replicate ENTRIES 0), poolIpa, pages, next := 1,
    free := Array.replicate LEVELS #[], used := Array.replicate LEVELS #[], dropped := false,
    relevelled := false, batched := 0 }

/-- `clear_all`: drops the whole tree; each used page goes to the end of its level's free list. -/
def clearAll (s : State) : State × TlbOp :=
  if s.used.all (·.isEmpty) then (s, .none)
  else
    let s := s.zero 0
    ({ s with free := (s.free.zip s.used).map (fun (f, u) => f ++ u),
              used := s.used.map fun _ => #[] }, .asid)

/-- The state `leaf_table` goes on from when `va`'s path does not fit: the tree dropped for room
(a flush by ASID owed) if no level has a free page, else the state as it was. -/
def State.dropForRoom (s : State) : State :=
  if s.free.all (·.isEmpty) then { (clearAll s).1 with dropped := true } else s

/-- Whether `leaf_table` re-levels the pool for `va`: the path does not fit, and still does not
after a drop for room. -/
def State.relevels (s : State) (va : Word) : Bool :=
  !s.fits (s.missing va) && !s.dropForRoom.fits (s.dropForRoom.missing va)

/-- `would_relevel`: `leaf_table`'s choice to re-level for `va`, made without changing anything.
A drop for room leaves the root empty, so the walk then lacks a table at each of the `LEVELS`
levels (`LEVELS = ROOT`), and each free list holds what its level's used list held: the levels
with no page to take are those whose used list is empty. -/
def State.wouldRelevel (s : State) (va : Word) : Bool :=
  if s.fits (s.missing va) then false
  else if !s.free.all (·.isEmpty) then true
  else decide (s.pages - s.next < (s.used.filter (·.isEmpty)).size)

/-- `leaf_table`: the leaf table for `va`, made as needed. Short of tables, a fill drops the tree
if no level has a free page, and re-levels the pool if it still does not fit; a re-level writes
nothing else, so no word changes level before the VM flush. -/
def leafTable (s : State) (va : Word) : State × Leaf :=
  if s.fits (s.missing va) then found (descend s ROOT 0)
  else
    let s := if s.free.all (·.isEmpty) then { (clearAll s).1 with dropped := true } else s
    if s.fits (s.missing va) then found (descend s ROOT 0) else (s.relevel, .relevelled)
where
  found : State × Option Nat → State × Leaf
    | (s, some page) => (s, .table page)
    | (s, none) => (s, .full)
  descend : State → Nat → Nat → State × Option Nat
    | s, 0, page => (s, some page)
    | s, l + 1, page =>
      let i := (Lane.index va (l + 1)).toNat
      match s.child (s.load page i) with
      | some c => descend s l c
      | none =>
        match s.alloc l with
        | (s, none) => (s, none)
        | (s, some c) => descend (s.store page i (Fence.poolTableDesc s.poolIpa c)) l c

/-- `fill_group`: maps the data leaves (R and not X) of entry `i`'s aligned group of `BATCH` that
kwemu could fill now, reading them from the kernel's leaf table at `table`; returns how many. -/
def fillGroup (mem : Word → Option Word) (len table : Word) (page i : Nat) (s : State) :
    State × Nat :=
  (List.range' (i / BATCH * BATCH) BATCH).foldl (init := (s, 0)) fun (s, n) j =>
    if j == i || s.load page j &&& Lane.VALID != 0 then (s, n)
    else
      match (Lane.checkedAdd table (BitVec.ofNat 64 (j * 8))).bind (Lane.load mem) with
      | none => (s, n)
      | some e =>
        let w := Lane.kernelLeaf len e
        match w, Lane.leafAttr w with
        | .leaf _ true _ false _, some d => (s.store page j d, n + 1)
        | _, _ => (s, n)

/-- `fill`: maps `va` for `a` if the kernel's tables at `pgd` allow it, with the eligible data
leaves of its group. `mem` is the memory of `len` bytes the lane reads. -/
def fill (mem : Word → Option Word) (len pgd va : Word) (a : Access) (s : State) :
    State × Fill :=
  match Lane.leafEntry mem pgd va with
  | none => (s, .fault a)
  | some (table, e) =>
    let w := Lane.kernelLeaf len e
    match (Lane.leafAttr w).filter (fun _ => w.allows a) with
    | none => (s, .fault a)
    | some want =>
      match leafTable s va with
      | (s, .relevelled) => (s, .relevelled)
      | (s, .full) => (s, .fault a)
      | (s, .table page) =>
        let i := (Lane.index va 0).toNat
        let old := s.load page i
        let s := s.store page i want
        let (s, n) := fillGroup mem len table page i s
        let s := { s with batched := s.batched + n }
        if old &&& Lane.VALID != 0 then (s, .upgraded (va &&& ~~~(Lane.PAGE - 1)))
        else (s, .mapped (want &&& Lane.UXN == 0))

/-- `Cleared`: what `clear_range` gathers, between page numbers `first` and `last`: the pages for
TLBI (at most `TLBI_PAGES`) and how many leaves it cleared. -/
structure Cleared where
  first : Nat
  last : Nat
  pages : Array Word
  n : Nat
  deriving Repr

/-- One cleared leaf for page number `v`. -/
def Cleared.leaf (c : Cleared) (v : Nat) : Cleared :=
  { c with n := c.n + 1,
           pages := if c.pages.size < TLBI_PAGES then c.pages.push (BitVec.ofNat 64 (v <<< 12))
             else c.pages }

/-- The entries of a table of `level` whose first page number is `vpn` that overlap
`c.first..=c.last`. -/
def Cleared.entries (c : Cleared) (level vpn : Nat) : List Nat :=
  let lo := (max c.first vpn - vpn) >>> (9 * level)
  let hi := min ((c.last - vpn) >>> (9 * level)) (ENTRIES - 1)
  List.range' lo (hi + 1 - lo)

/-- `clear_in`: clears the leaves in range under table `page` of `level`, whose first page number
is `vpn`. -/
def clearIn : Nat → Nat → Nat → State × Cleared → State × Cleared
  | 0, page, vpn, (s, c) =>
    (c.entries 0 vpn).foldl (init := (s, c)) fun (s, c) i =>
      if s.load page i &&& Lane.VALID == 0 then (s, c)
      else (s.store page i 0, c.leaf (vpn + i))
  | l + 1, page, vpn, (s, c) =>
    (c.entries (l + 1) vpn).foldl (init := (s, c)) fun (s, c) i =>
      let d := s.load page i
      if d &&& Lane.VALID == 0 then (s, c)
      else
        match s.child d with
        | some ch => clearIn l ch (vpn + (i <<< (9 * (l + 1)))) (s, c)
        | none => (s, c)

/-- `clear_range`: clears the leaves of the pages `s..e` touches (kw_flush_tlb_range). -/
def clearRange (s e : Word) (st : State) : State × TlbOp :=
  if e ≤ s ∨ s >>> VA_BITS ≠ 0 then (st, .none)
  else
    let top : Word := (1 <<< VA_BITS) - 1
    let last := if e - 1 ≤ top then e - 1 else top
    let (st, c) := clearIn ROOT 0 0 (st, ⟨(s >>> 12).toNat, (last >>> 12).toNat, #[], 0⟩)
    (st, if c.n == 0 then .none else if c.n > TLBI_PAGES then .asid else .pages c.pages.toList)

/-- `take_pending`: the operation fills left by dropping the tree (asid) or re-levelling the pool
(vm, which outranks it), once. -/
def takePending (s : State) : State × TlbOp :=
  let op := if s.relevelled then TlbOp.vm else if s.dropped then .asid else .none
  ({ s with dropped := false, relevelled := false }, op)

/-- `take_batched`: how many neighbours batch fills mapped since the last call. -/
def takeBatched (s : State) : State × Nat :=
  ({ s with batched := 0 }, s.batched)

end Wall.Shadow
