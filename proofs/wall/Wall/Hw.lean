-- SPDX-License-Identifier: MIT
-- Copyright (C) 2026 unkernel contributors

import Wall.Arm
import Wall.Fence
import Std.Tactic.BVDecide

/-!
What the CPU may keep in its TLBs and walk caches for the lane's EL1&0 translation regime, what EL0
may use of it, and what the three TLB maintenance instructions the stub issues take out of it. Read
from the Arm Architecture Reference Manual for A-profile (DDI 0487), chapter "The AArch64 Virtual
Memory System Architecture" (sections "Translation table descriptor formats", "Translation table
walks", "Address tagging", "Translation Lookaside Buffers (TLBs)" and "TLB maintenance
requirements"), chapter "The A64 System Instruction Class" (section "A64 System instructions for
TLB maintenance"), and the TTBR0_EL1 register description, for the configuration the lane uses:
TTBR0_EL1 with T0SZ = 16 and a 4 KiB granule (walks start at level 0; four levels; 48-bit
addresses), TBI0 = 1, DS = 0, and the ASID from TTBR0_EL1.

The model gives the CPU at least the freedom Arm gives it, so that what the model says no TLB
holds, no TLB holds:

- The CPU may add, at any time while the VM's EL1&0 regime is in context, any entry a walk of the
  current table words allows, starting at the root or below a walk entry it already holds
  (`Fill`). It may also cache entries Arm forbids it to cache (descriptors with AF = 0, or with an
  output address too large), which only adds entries.
- No entry leaves the model's cache on its own. A real TLB may evict any entry at any time; that
  only takes translations away.
- A TLBI removes only what Arm says it removes (`apply`).

One cache stands for every TLB and walk cache that can hold entries of this VM, on every core of
the inner shareable domain, for every vCPU of the VM. Arm ARM (DDI 0487), "Translation Lookaside
Buffers (TLBs)" ("TLB matching"): an entry belongs to the PE that cached it and is matched by the
VMID, the ASID (unless the entry is global) and the address; nothing in it names a vCPU, so every
vCPU of the VM that later runs on that PE may use it. The TTBR0_EL1 description (CnP, bit 0, with
FEAT_TTCNP): with CnP = 0, as in every TTBR0 value the lane writes (`Fence.ttbr0`; bits 11:0 are
clear, `l2_ttbr_roots`), a PE uses only the entries it cached itself; but Hypervisor.framework may
run any vCPU on any PE, so over time every PE's entries can reach every vCPU. The stub issues only
the inner shareable TLBIs, which act on the entries of every PE. A cache per vCPU would rest on an
assumption about how Hypervisor.framework flushes a PE between two vCPUs of the same VM, which is
not verified, and it would let the CPU do less than it can. In this one cache a global leaf entry
(nG = 0) cached under one vCPU's ASID is usable at once by every vCPU.

Levels are Arm's: 0 is the root and 3 the last level. (The shadow, after kwemu, numbers the root 3
and the last level 0: Arm's level `k` is the shadow's level `3 - k`.) `pool a` is the 64-bit word
the table walker reads at IPA `a`, whatever stage 2 maps there: the pool's words as they are, which
after a CPU reset may still hold old tables in pages the root no longer reaches, and any other word
a walk could reach; `none` where the read faults at stage 2, which ends the walk with nothing
cached.
-/

namespace Wall

/-- The TLB maintenance instructions the stub issues.

Arm ARM (DDI 0487), "A64 System instructions for TLB maintenance" (the TLBI VAE1IS, TLBI ASIDE1IS
and TLBI VMALLE1IS descriptions): each acts on the stage 1 entries of the EL1&0 regime of the
current VMID, in every PE of the inner shareable domain. -/
inductive Tlbi
  /-- TLBI VAE1IS: by ASID and virtual address (the operand's bits 63:48 and 43:0, VA[55:12]). -/
  | vae1is (asid va : Word)
  /-- TLBI ASIDE1IS: by ASID (the operand's bits 63:48). -/
  | aside1is (asid : Word)
  /-- TLBI VMALLE1IS: every entry of the VM. -/
  | vmalle1is
  deriving DecidableEq, Repr

namespace Hw

/-- Bits 47:12 of a descriptor: the next-level table address of a table descriptor, and the output
address of a block or page descriptor.

Arm ARM (DDI 0487), "Translation table descriptor formats": with the 4 KiB granule and DS = 0 (no
52-bit addresses), a table descriptor holds the next-level table address in bits 47:12, and a block
or page descriptor its output address in the upper bits of 47:12. -/
def ADDR : Word := ((1 <<< 48) - 1) &&& ~~~0xfff

/-- nG, bit 11 of a block or page descriptor.

Arm ARM (DDI 0487), "Translation table descriptor formats" (the lower attributes of a block or page
descriptor) and "Translation Lookaside Buffers (TLBs)" ("Global and process-specific translation
table entries"): with nG = 0 the entry is global and matches every ASID; with nG = 1 it matches only
the ASID current when it was cached. -/
def NG : Word := 1 <<< 11

/-- The Contiguous bit, bit 52 of a block or page descriptor.

Arm ARM (DDI 0487), "Translation table descriptor formats" (the upper attributes) and "The
Contiguous bit": with the 4 KiB granule, a descriptor with the bit set lets the CPU cache one entry
for the aligned group of 16 adjacent entries of its table. -/
def CONTIGUOUS : Word := 1 <<< 52

/-- The page number a TLB entry is tagged with: VA[55:12].

Arm ARM (DDI 0487), "Address tagging" (with TBI0 = 1 the top byte, VA[63:56], takes no part in
translation or in TLB matching) and the TLBI VAE1IS description (its operand carries VA[55:12]). -/
def page (va : Word) : Word := (va >>> 12) &&& ((1 <<< 44) - 1)

/-- Whether `va` lies in TTBR0_EL1's range: VA[55:48] all zero.

Arm ARM (DDI 0487), "Translation table walks" (the input address size: with T0SZ = 16, TTBR0_EL1
translates the addresses whose bits 55:48 are zero once the tag is ignored; any other address with
bit 55 clear gives a Translation fault at level 0) and "Address tagging". -/
def inRange (va : Word) : Bool := (va >>> 48) &&& 0xff == 0

/-- The part of `va`'s page number that an entry for a table of `level` stands for: VA[55:39] at
level 0, VA[55:30] at level 1, VA[55:21] at level 2 and VA[55:12] (the page) at level 3.

Arm ARM (DDI 0487), "Translation table walks" (with the 4 KiB granule, level 0 resolves VA[47:39],
level 1 VA[38:30], level 2 VA[29:21] and level 3 VA[20:12], so a descriptor read at a level serves
every address that agrees with the walked one in the bits above that level's) and the TLBI VAE1IS
description (an entry from a level above the final one is matched by those address bits). -/
def prefixAt (va : Word) (level : Nat) : Word := page va >>> (9 * (3 - level))

/-- The index of `va` in a table of `level`: VA[47:39], VA[38:30], VA[29:21] or VA[20:12].

Arm ARM (DDI 0487), "Translation table walks" (4 KiB granule: 9 bits of the address resolved per
level, 8-byte descriptors). -/
def index (va : Word) (level : Nat) : Word := prefixAt va level &&& 511

/-- The descriptor the walker reads for `va` in the table at `table` of `level`: the word at the
table's address plus `va`'s index times 8.

Arm ARM (DDI 0487), "Translation table walks" (the descriptor address is the table's base address
with the level's index of the input address, in 8-byte steps) and "Single-copy atomicity" (the
walker reads each aligned 64-bit descriptor with one single-copy atomic read, so `pool` gives one
whole word per address). -/
def read (pool : Word → Option Word) (va : Word) (level : Nat) (table : Word) : Option Word :=
  pool (table + index va level * 8)

/-- Whether `d`, read at `level`, is a table descriptor: bits 1:0 = 0b11 at levels 0 to 2.

Arm ARM (DDI 0487), "Translation table descriptor formats". -/
def isTable (level : Nat) (d : Word) : Bool :=
  decide (level < 3) && d &&& 0b11 == 0b11

/-- Whether `d`, read at `level`, ends the walk in a translation: a page descriptor at level 3
(bits 1:0 = 0b11) or a block descriptor at level 1 or 2 (bits 1:0 = 0b01).

Arm ARM (DDI 0487), "Translation table descriptor formats": bit 0 clear is an invalid descriptor;
with the 4 KiB granule and DS = 0 a block descriptor at level 0 is invalid, and so is bits 1:0 =
0b01 at level 3. Each of these gives a Translation fault. The lane writes no block descriptor; the
model lets the CPU use one wherever the words hold one. -/
def isLeaf (level : Nat) (d : Word) : Bool :=
  (level == 3 && d &&& 0b11 == 0b11) || ((level == 1 || level == 2) && d &&& 0b11 == 0b01)

/-- Whether a leaf descriptor is global: nG, bit 11, clear.

Arm ARM (DDI 0487), "Translation table descriptor formats" (nG in the lower attributes of block and
page descriptors) and "Translation Lookaside Buffers (TLBs)" ("Global and process-specific
translation table entries": a global entry matches every ASID). -/
def global (d : Word) : Bool := d &&& NG == 0

/-- How many low bits of the page number one cached entry for a leaf `d` found at `level` spans:
none for a page, 9 for a level 2 block, 18 for a level 1 block, and 4 more with the Contiguous bit
(`CONTIGUOUS`).

Arm ARM (DDI 0487), "Translation table descriptor formats" (with the 4 KiB granule a level 2 block
maps 2 MiB and a level 1 block 1 GiB) and "The Contiguous bit" (the bit makes one entry cover 16
adjacent, aligned descriptors of the same level). -/
def span (level : Nat) (d : Word) : Nat :=
  9 * (3 - level) + (if d &&& CONTIGUOUS != 0 then 4 else 0)

/-- The output address a cached entry for leaf `d`, found at `level`, gives page `vpn`: `d`'s
output address with its low `span level d` page-number bits taken from `vpn`.

Arm ARM (DDI 0487), "Translation table descriptor formats" (a level 1 block holds OA[47:30] and a
level 2 block OA[47:21]; an address in the block translates to that base plus its offset in the
block) and "The Contiguous bit" (one entry translates the whole aligned group: the group's base
plus the address's offset in the group). A misprogrammed group, whose descriptors disagree, has
CONSTRAINED UNPREDICTABLE results that this does not list; the lane writes no Contiguous bit. -/
def outputAddr (level : Nat) (d vpn : Word) : Word :=
  let low : Word := (((1 <<< span level d) - 1) <<< 12) &&& ADDR
  (d &&& ADDR &&& ~~~low) ||| ((vpn <<< 12) &&& low)

/-- The page descriptor a cached entry for leaf `d`, found at `level`, gives page `vpn`: `d`'s
attributes, the page's output address (`outputAddr`), bits 1:0 = 0b11 and the Contiguous bit clear.
For a page descriptor without the Contiguous bit this is `d` itself (`asPage_page`).

Arm ARM (DDI 0487), "Translation table descriptor formats": block and page descriptors carry the
same attribute fields (the lower attributes, bits 11:2, with AP and nG, and the upper attributes,
bits 63:50, with UXN); they differ in bits 1:0 and in where the output address ends. So the
translation of one page through a block or a contiguous entry is that of this page descriptor. -/
def asPage (level : Nat) (d vpn : Word) : Word :=
  (d &&& ~~~(ADDR ||| 0b11 ||| CONTIGUOUS)) ||| outputAddr level d vpn ||| 0b11

/-- What EL0 may do through a leaf `d`, a page or a block: what `Arm.el0Page` gives a page
descriptor with `d`'s attributes (`Arm.el0Page` alone gives a block, bits 1:0 = 0b01, nothing).

Arm ARM (DDI 0487), "Translation table descriptor formats" (as `asPage`) and "Memory access
control" (AP and UXN mean the same in a block and in a page descriptor). -/
def el0Rights (d : Word) : Arm.Rights := Arm.el0Page (d ||| 0b11)

/-- A leaf entry: the CPU may translate page `vpn` through leaf descriptor `desc`, read at `level`
(3 for a page, 1 or 2 for a block), for ASID `asid` (and for every ASID if `desc` is global). The
page descriptor it gives the page is `asPage level desc vpn`.

Arm ARM (DDI 0487), "Translation Lookaside Buffers (TLBs)": a TLB entry holds the translation of a
walk that ended in a block or page descriptor, tagged with the VMID and, for a non-global entry,
the ASID. An entry from a block or a contiguous group covers the whole block or group; the model
keeps one entry per page of it, which matches no address the one entry would not. -/
structure LeafEntry where
  asid : Word
  vpn : Word
  level : Nat
  desc : Word
  deriving DecidableEq, Repr

/-- A walk entry: for ASID `asid` and the addresses whose `prefixAt _ level` is `vaPrefix`, the
table descriptor at `level` links the table at `table`, of level `level + 1`.

Arm ARM (DDI 0487), "Translation Lookaside Buffers (TLBs)" (a TLB may hold entries from any level of
a walk, not only from its last level: intermediate caching of the walk, or walk caches; such an
entry lets a later walk start below the root) and "TLB maintenance requirements" (such entries are
tagged with the ASID of the walk, and TLBI by ASID, or by address without the "last level" hint,
removes them). -/
structure WalkEntry where
  asid : Word
  level : Nat
  vaPrefix : Word
  table : Word
  deriving DecidableEq, Repr

/-- Whether EL0, running with `asid`, may translate `va` with leaf entry `e`.

Arm ARM (DDI 0487), "Translation Lookaside Buffers (TLBs)" ("TLB matching" and "Global and
process-specific translation table entries"). -/
def LeafEntry.usable (e : LeafEntry) (asid va : Word) : Bool :=
  e.vpn == page va && (e.asid == asid || global e.desc)

/-- Whether a walk for `va` with `asid` may start below walk entry `w`: same ASID, and `va` agrees
with the walked address in the bits above `w`'s level.

Arm ARM (DDI 0487), the TLBI ASIDE1IS and TLBI VAE1IS descriptions (an entry "from a level of
lookup above the final level" is one of the ASID's entries and serves the addresses of its range)
and "Translation Lookaside Buffers (TLBs)" ("TLB matching"). -/
def WalkEntry.covers (w : WalkEntry) (asid va : Word) : Bool :=
  w.asid == asid && w.vaPrefix == prefixAt va w.level

/-- What the TLBs and walk caches of the inner shareable domain hold for the VM. -/
structure Cache where
  leaves : List LeafEntry
  walks : List WalkEntry
  deriving DecidableEq, Repr

def Cache.empty : Cache := ⟨[], []⟩

/-- `Walks pool va k t k' t'`: from the table at `t` of level `k`, the walk for `va` follows valid
table descriptors down to the table at `t'` of level `k'`.

Arm ARM (DDI 0487), "Translation table walks" (a walk reads one descriptor per level; a table
descriptor gives the address of the next level's table, bits 47:12) and "Translation table
descriptor formats" (`isTable`). -/
inductive Walks (pool : Word → Option Word) (va : Word) : Nat → Word → Nat → Word → Prop
  | here (k : Nat) (t : Word) : Walks pool va k t k t
  | down (k : Nat) (t td : Word) (k' : Nat) (t' : Word) :
      read pool va k t = some td → isTable k td = true →
      Walks pool va (k + 1) (td &&& ADDR) k' t' → Walks pool va k t k' t'

/-- Where a walk for `va` with `asid` may start: at level 0, in the table whose address is the BADDR
field of the TTBR0_EL1 value `root`, or below a walk entry the CPU holds for `asid` and `va`.

Arm ARM (DDI 0487), the TTBR0_EL1 description (BADDR, bits 47:1, is the level 0 table's address;
with a 4 KiB level 0 table, BADDR[11:1] are RES0 and taken as zero here, and the lane's values have
them zero; CnP is bit 0 and the ASID bits 63:48, neither part of the address), "Translation table
walks" (with T0SZ = 16 and the 4 KiB granule the walk starts at level 0) and "Translation Lookaside
Buffers (TLBs)" (a cached walk entry lets a walk start below the root). -/
inductive Start (c : Cache) (root asid va : Word) : Nat → Word → Prop
  | root : Start c root asid va 0 (root &&& ADDR)
  | cached (w : WalkEntry) : w ∈ c.walks → w.covers asid va = true →
      Start c root asid va (w.level + 1) w.table

/-- `Fetch c pool root asid va d`: EL0, running with the TTBR0_EL1 value `root` and `asid`, may
translate `va` with page descriptor `d`: from a leaf entry the CPU holds, or by a walk that starts
at the root or below a walk entry the CPU holds and reads the table words as they are now.

`d` is the page descriptor the translation gives `va`'s page (`asPage`): bits 1:0 = 0b11, the
page's output address (`outputAddr`) and the leaf's attributes, for a page, a block or a contiguous
entry alike. So `Arm.el0Page d` is what EL0 may do through it (`el0Page_asPage`), and `d &&& ADDR`
is its output address; the table descriptors on the way can only take EL0 rights away
(`Arm.el0Table`).

Arm ARM (DDI 0487), "Translation Lookaside Buffers (TLBs)" and "Translation table walks". When more
than one entry matches `va`, `Fetch` relates `va` to each of them; what else Arm allows then (a TLB
conflict abort, and CONSTRAINED UNPREDICTABLE results for a change made without break-before-make)
is not modelled. -/
inductive Fetch (c : Cache) (pool : Word → Option Word) (root asid va : Word) : Word → Prop
  | hit (e : LeafEntry) : inRange va = true → e ∈ c.leaves → e.usable asid va = true →
      Fetch c pool root asid va (asPage e.level e.desc e.vpn)
  | walk (k : Nat) (t : Word) (k' : Nat) (t' d : Word) : inRange va = true →
      Start c root asid va k t → Walks pool va k t k' t' →
      read pool va k' t' = some d → isLeaf k' d = true →
      Fetch c pool root asid va (asPage k' d (page va))

/-- `Fill c pool root asid c'`: while the VM's EL1&0 regime is in context with the TTBR0_EL1 value
`root` and `asid` (the vCPU runs, at EL0 or in the stub at EL1), the CPU may turn cache `c` into
`c'` by adding entries, one at a time, each from a walk of the words as they are (for any address,
from any start the CPU holds, entries added before included): a walk entry for a valid table
descriptor the walk reads, or a leaf entry for the block or page descriptor it ends in, for any page
that descriptor's entry covers.

Arm ARM (DDI 0487), "Translation Lookaside Buffers (TLBs)" (the CPU may walk and cache at any time,
speculatively too), "Out-of-context translation regimes" (a PE makes no walk and caches no entry for
a translation regime that is not in context: while the PE runs at EL2, the VM's EL1&0 regime is out
of context, and nothing is filled for it; those rules speak of EL2 and EL3 only, so that nothing is
filled for it while host code runs at EL0 with the vCPU stopped is not Arm-given but assumption 2 in
docs/wall.md, about macOS) and "TLB maintenance requirements" (a translation table entry that gives
a Translation fault, an Address size fault or an Access flag fault is never held in a TLB): an entry
is added only for a descriptor that is valid at its level (`isTable`, `isLeaf`). Invalid entries are
never cached, so a newly stored valid descriptor needs no TLBI to be seen, only the barriers. -/
inductive Fill (c : Cache) (pool : Word → Option Word) (root asid : Word) : Cache → Prop
  | refl : Fill c pool root asid c
  | leaf (c₁ : Cache) (va : Word) (k : Nat) (t : Word) (k' : Nat) (t' d vpn : Word) :
      Fill c pool root asid c₁ → inRange va = true → Start c₁ root asid va k t →
      Walks pool va k t k' t' → read pool va k' t' = some d → isLeaf k' d = true →
      vpn >>> span k' d = page va >>> span k' d →
      Fill c pool root asid { c₁ with leaves := ⟨asid, vpn, k', d⟩ :: c₁.leaves }
  | table (c₁ : Cache) (va : Word) (k : Nat) (t : Word) (k' : Nat) (t' td : Word) :
      Fill c pool root asid c₁ → inRange va = true → Start c₁ root asid va k t →
      Walks pool va k t k' t' → read pool va k' t' = some td → isTable k' td = true →
      Fill c pool root asid
        { c₁ with walks := ⟨asid, k', prefixAt va k', td &&& ADDR⟩ :: c₁.walks }

/-- `FillIf on c pool root asid c'`: what the CPU may fill with TTBR0 walks on (`on`, TCR_EL1.EPD0 =
0), as `Fill` says, or off (EPD0 = 1): then it makes no walk for an address TTBR0 translates, from
the root or below a walk entry it holds, so it adds nothing.

Arm ARM (DDI 0487), D24.2.200 TCR_EL1 (EPD0, bit 7: when 1, a TLB miss on a virtual address that is
translated using TTBR0_EL1 generates a Translation fault, and no translation table walk is
performed). That gives no walk from the root. That no walk continues below a walk entry cached while
EPD0 was 0 the manual does not settle: TCR_EL1 lets EPD0 = 0 be cached in a TLB, walk caches
included (D8.17, R_RVJDB), and asks for TLB invalidation after such a field changes (D8.17,
R_VNRFW; K1.2.3). That half is an assumption of its own, 3h in docs/wall.md. -/
def FillIf : Bool → Cache → (Word → Option Word) → Word → Word → Cache → Prop
  | true, c, pool, root, asid, c' => Fill c pool root asid c'
  | false, c, _, _, _, c' => c' = c

/-- What a TLBI leaves of the cache.

Arm ARM (DDI 0487), "A64 System instructions for TLB maintenance" (the TLBI VAE1IS, TLBI ASIDE1IS
and TLBI VMALLE1IS descriptions) and "TLB maintenance requirements" (the scope of TLB maintenance
instructions):

- TLBI VMALLE1IS removes every stage 1 entry of the VM's EL1&0 regime, of every ASID, global entries
  included, from every level of the walk.
- TLBI ASIDE1IS removes the non-global entries of the ASID, from every level of the walk. A global
  leaf entry stays.
- TLBI VAE1IS removes the entries that would translate the address, from every level of the walk
  (it has no "last level" hint): the leaf entries for its page that are global or of the ASID, and
  the walk entries of the ASID whose range holds the address. -/
def apply : Tlbi → Cache → Cache
  | .vmalle1is, _ => Cache.empty
  | .aside1is a, c =>
    ⟨c.leaves.filter fun e => !(e.asid == a && !global e.desc), c.walks.filter fun w => w.asid != a⟩
  | .vae1is a va, c =>
    ⟨c.leaves.filter fun e => !e.usable a va, c.walks.filter fun w => !w.covers a va⟩

/-- A list of TLBIs, run in order; the stub's `dsb ish` waits for all of them before EL0 runs. -/
def run (ops : List Tlbi) (c : Cache) : Cache :=
  ops.foldl (fun c op => apply op c) c

/-- `c` holds no entry of `asid` but global leaf entries: what TLBI ASIDE1IS leaves. -/
def Cache.NoAsid (c : Cache) (asid : Word) : Prop :=
  (∀ e ∈ c.leaves, e.asid = asid → global e.desc = true) ∧ ∀ w ∈ c.walks, w.asid ≠ asid

/-- `c` holds no entry of `asid` for `va`'s page, global leaf entries aside: no non-global leaf
entry of `asid` for the page and no walk entry of `asid` whose range holds `va`. -/
def Cache.NoPage (c : Cache) (asid va : Word) : Prop :=
  (∀ e ∈ c.leaves, e.vpn = page va → e.asid = asid → global e.desc = true) ∧
    ∀ w ∈ c.walks, w.covers asid va = false

/-- `c'` holds no entry that `c` does not. -/
def Cache.Sub (c' c : Cache) : Prop :=
  (∀ e ∈ c'.leaves, e ∈ c.leaves) ∧ ∀ w ∈ c'.walks, w ∈ c.walks

/-! The page descriptor of a `Fetch` result. -/

/-- EL0's rights through the page descriptor a leaf gives a page are those of the leaf, whatever
its level and page. -/
theorem el0Page_asPage (level : Nat) (d vpn : Word) :
    Arm.el0Page (asPage level d vpn) = el0Rights d := by
  simp only [asPage, outputAddr, el0Rights]
  generalize ((1 : Word) <<< span level d) = x
  simp only [Arm.el0Page, ADDR, CONTIGUOUS, Arm.Rights.mk.injEq]
  bv_decide

/-- A page descriptor without the Contiguous bit gives its page itself. -/
theorem asPage_page (d vpn : Word) (h3 : d &&& 0b11 = 0b11) (hc : d &&& CONTIGUOUS = 0) :
    asPage 3 d vpn = d := by
  have hs : span 3 d = 0 := by simp [span, hc]
  simp only [asPage, outputAddr, hs]
  simp only [ADDR, CONTIGUOUS] at hc ⊢
  revert h3 hc
  bv_decide

/-- `Fetch.hit` with the result written as any word equal to it. -/
theorem Fetch.hit_eq {c : Cache} {pool : Word → Option Word} {root asid va d : Word}
    (e : LeafEntry) (hr : inRange va = true) (he : e ∈ c.leaves) (hu : e.usable asid va = true)
    (hd : asPage e.level e.desc e.vpn = d) : Fetch c pool root asid va d := by
  subst hd
  exact .hit e hr he hu

/-- `Fetch.walk` with the result written as any word equal to it. -/
theorem Fetch.walk_eq {c : Cache} {pool : Word → Option Word} {root asid va d : Word}
    (k : Nat) (t : Word) (k' : Nat) (t' l : Word) (hr : inRange va = true)
    (hs : Start c root asid va k t) (hw : Walks pool va k t k' t')
    (hl : read pool va k' t' = some l) (hleaf : isLeaf k' l = true)
    (hd : asPage k' l (page va) = d) : Fetch c pool root asid va d := by
  subst hd
  exact .walk k t k' t' l hr hs hw hl hleaf

end Hw

/-! The three TLBIs. -/

/-- TLBI VMALLE1IS leaves the cache empty: no leaf or walk entry of any ASID, global ones
included. -/
theorem hw_vmall_empties (c : Hw.Cache) : Hw.apply .vmalle1is c = Hw.Cache.empty := rfl

/-- A cache that holds a leaf entry and a walk entry. -/
example :
    Hw.apply .vmalle1is ⟨[⟨1, 0, 3, 0x0060_0000_0000_1f43⟩], [⟨1, 2, 0, 0x1_0000_3000⟩]⟩ =
      Hw.Cache.empty :=
  hw_vmall_empties _

/-- TLBI ASIDE1IS for `asid` leaves no walk entry of `asid` and no leaf entry of `asid` but global
ones (nG = 0, which Arm keeps). -/
theorem hw_asid_removes (asid : Word) (c : Hw.Cache) :
    (∀ e ∈ (Hw.apply (.aside1is asid) c).leaves, e.asid = asid → Hw.global e.desc = true) ∧
      ∀ w ∈ (Hw.apply (.aside1is asid) c).walks, w.asid ≠ asid := by
  refine ⟨fun e he hasid => ?_, fun w hw => ?_⟩
  · simpa [Hw.apply, hasid] using (List.mem_filter.1 he).2
  · simpa [Hw.apply] using (List.mem_filter.1 hw).2

/-- CPU 0's ASID (`Fence.asid 0`, 1): a flush by ASID takes its leaf entry and its walk entry, and
keeps CPU 1's leaf entry and a global leaf entry (the shadow's leaf with nG cleared). -/
example :
    Hw.apply (.aside1is (BitVec.ofNat 64 (Fence.asid 0)))
        ⟨[⟨1, 0, 3, 0x0060_0000_0000_1f43⟩, ⟨2, 0, 3, 0x0060_0000_0000_1f43⟩,
          ⟨1, 0, 3, 0x0060_0000_0000_1743⟩], [⟨1, 2, 0, 0x1_0000_3000⟩]⟩ =
      ⟨[⟨2, 0, 3, 0x0060_0000_0000_1f43⟩, ⟨1, 0, 3, 0x0060_0000_0000_1743⟩], []⟩ := by
  decide

/-- TLBI VAE1IS for `asid` and `va` leaves nothing EL0 with `asid` could use for `va`: no leaf
entry for `va`'s page that is of `asid` or global, and no walk entry of `asid` whose range holds
`va` (walk-cache entries included). -/
theorem hw_va_removes (asid va : Word) (c : Hw.Cache) :
    (∀ e ∈ (Hw.apply (.vae1is asid va) c).leaves, e.usable asid va = false) ∧
      ∀ w ∈ (Hw.apply (.vae1is asid va) c).walks, w.covers asid va = false := by
  refine ⟨fun e he => ?_, fun w hw => ?_⟩
  · simpa [Hw.apply] using (List.mem_filter.1 he).2
  · simpa [Hw.apply] using (List.mem_filter.1 hw).2

/-- A flush of page 0 for ASID 1 takes its leaf entry, the global leaf entry for the page and the
walk entry whose range holds it, and keeps the leaf entry of page 1 and a walk entry of ASID 2. -/
example :
    Hw.apply (.vae1is 1 0)
        ⟨[⟨1, 0, 3, 0x0060_0000_0000_1f43⟩, ⟨1, 1, 3, 0x0060_0000_0000_2f43⟩,
          ⟨2, 0, 3, 0x0060_0000_0000_1743⟩],
          [⟨1, 2, 0, 0x1_0000_3000⟩, ⟨2, 2, 0, 0x1_0000_3000⟩]⟩ =
      ⟨[⟨1, 1, 3, 0x0060_0000_0000_2f43⟩], [⟨2, 2, 0, 0x1_0000_3000⟩]⟩ := by
  decide

namespace Hw

/-! What the TLBIs leave, as the stub's specification uses it. -/

theorem Cache.Sub.refl (c : Cache) : c.Sub c := ⟨fun _ h => h, fun _ h => h⟩

theorem Cache.Sub.trans {a b c : Cache} (h₁ : a.Sub b) (h₂ : b.Sub c) : a.Sub c :=
  ⟨fun e he => h₂.1 e (h₁.1 e he), fun w hw => h₂.2 w (h₁.2 w hw)⟩

/-- A TLBI only removes entries. -/
theorem apply_sub (op : Tlbi) (c : Cache) : (apply op c).Sub c := by
  cases op with
  | vmalle1is => exact ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
  | aside1is a => exact ⟨fun _ h => (List.mem_filter.1 h).1, fun _ h => (List.mem_filter.1 h).1⟩
  | vae1is a va => exact ⟨fun _ h => (List.mem_filter.1 h).1, fun _ h => (List.mem_filter.1 h).1⟩

theorem run_cons (op : Tlbi) (ops : List Tlbi) (c : Cache) :
    run (op :: ops) c = run ops (apply op c) := rfl

/-- A list of TLBIs only removes entries. -/
theorem run_sub : ∀ (ops : List Tlbi) (c : Cache), (run ops c).Sub c
  | [], c => Cache.Sub.refl c
  | op :: ops, c => (run_sub ops (apply op c)).trans (apply_sub op c)

theorem Cache.NoPage.mono {c c' : Cache} {asid va : Word} (h : c.NoPage asid va)
    (hs : c'.Sub c) : c'.NoPage asid va :=
  ⟨fun e he => h.1 e (hs.1 e he), fun w hw => h.2 w (hs.2 w hw)⟩

/-- No entry of `asid` leaves none for any page. -/
theorem Cache.NoAsid.noPage {c : Cache} {asid : Word} (h : c.NoAsid asid) (va : Word) :
    c.NoPage asid va := by
  refine ⟨fun e he _ ha => h.1 e he ha, fun w hw => ?_⟩
  simp [WalkEntry.covers, h.2 w hw]

theorem Cache.empty_noAsid (asid : Word) : Cache.empty.NoAsid asid :=
  ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩

theorem Cache.empty_noPage (asid va : Word) : Cache.empty.NoPage asid va :=
  (Cache.empty_noAsid asid).noPage va

theorem aside1is_noAsid (asid : Word) (c : Cache) : (apply (.aside1is asid) c).NoAsid asid :=
  hw_asid_removes asid c

theorem vae1is_noPage (asid va : Word) (c : Cache) :
    (apply (.vae1is asid va) c).NoPage asid va := by
  refine ⟨fun e he hv ha => ?_, (hw_va_removes asid va c).2⟩
  have h := (hw_va_removes asid va c).1 e he
  simp [LeafEntry.usable, hv, ha] at h

/-- One TLBI VAE1IS per page of a list leaves no entry of `asid` for any of them, global leaf
entries aside. -/
theorem run_vae1is_noPage (asid : Word) :
    ∀ (vs : List Word) (c : Cache), ∀ v ∈ vs, (run (vs.map (.vae1is asid)) c).NoPage asid v
  | [], _, _, hv => nomatch hv
  | a :: vs, c, v, hv => by
    rw [List.map_cons, run_cons]
    rcases List.mem_cons.1 hv with h | h
    · subst h
      exact (vae1is_noPage asid _ c).mono (run_sub _ _)
    · exact run_vae1is_noPage asid vs _ v h

/-- A cache that holds no leaf entry EL0 with `asid` could use for `va` and no walk entry whose
range holds `va` leaves EL0 only a walk from the root: every `Fetch` of `va` is the page
descriptor of a leaf that such a walk reaches. -/
theorem fetch_from_root {c : Cache} {pool : Word → Option Word} {root asid va d : Word}
    (hl : ∀ e ∈ c.leaves, e.usable asid va = false) (hw : ∀ w ∈ c.walks, w.covers asid va = false)
    (h : Fetch c pool root asid va d) :
    ∃ k t l, Walks pool va 0 (root &&& ADDR) k t ∧ read pool va k t = some l ∧
      isLeaf k l = true ∧ d = asPage k l (page va) := by
  cases h with
  | hit e _ he hu => simp [hl e he] at hu
  | walk k t k' t' l _ hs hws hr hleaf =>
    cases hs with
    | root => exact ⟨k', t', l, hws, hr, hleaf, rfl⟩
    | cached w hw' hc => simp [hw w hw'] at hc

end Hw

/-- After TLBI VAE1IS for `asid` and `va`, EL0 with `asid` translates `va` only by a walk from the
root (the BADDR of the TTBR0_EL1 value), of the table words as they are: no leaf entry and no walk
entry from before is left for it, and what EL0 uses is the page descriptor of the leaf that walk
reaches. -/
theorem hw_va_fresh (pool : Word → Option Word) (root asid va d : Word) (c : Hw.Cache)
    (h : Hw.Fetch (Hw.apply (.vae1is asid va) c) pool root asid va d) :
    ∃ k t l, Hw.Walks pool va 0 (root &&& Hw.ADDR) k t ∧ Hw.read pool va k t = some l ∧
      Hw.isLeaf k l = true ∧ d = Hw.asPage k l (Hw.page va) :=
  Hw.fetch_from_root (hw_va_removes asid va c).1 (hw_va_removes asid va c).2 h

/-! Examples: the model's walks and fills on a pool of CPU 2 of 4. -/

namespace Hw

/-- CPU 2 of 4: its TTBR0_EL1 value (`Fence.ttbr0`), its ASID and its pool's IPA. -/
private def root2 : Word := Fence.ttbr0 4 2
private def asid2 : Word := BitVec.ofNat 64 (Fence.asid 2)
private def pool2 : Word := BitVec.ofNat 64 (Fence.poolSlot 4 2).ipa

/-- The walk starts at the pool's first page: TTBR0_EL1's BADDR is the pool's IPA, the ASID sits in
bits 63:48, and CnP (bit 0) is clear. -/
example : root2 &&& ADDR = pool2 ∧ root2 >>> 48 = asid2 ∧ root2 &&& 1 = 0 := by
  decide

/-- The shadow leaf of layer 1's examples (PTE `0x4d7`): page 0x1000, EL0 read and write, no EL0
execute. -/
private def leaf1 : Word := 0x0060_0000_0000_1f43

/-- A pool whose pages 0 to 3 make the walk of address 0: page 0 (the root) links page 1, page 1
links page 2, page 2 links page 3 (`Fence.poolTableDesc`), and page 3 holds `leaf1`. Every other
word is 0. -/
private def pool4 (a : Word) : Option Word :=
  if a = pool2 then some (Fence.poolTableDesc pool2 1)
  else if a = pool2 + 0x1000 then some (Fence.poolTableDesc pool2 2)
  else if a = pool2 + 0x2000 then some (Fence.poolTableDesc pool2 3)
  else if a = pool2 + 0x3000 then some leaf1
  else some 0

/-- The walk of address 0 in `pool4`, from the BADDR of CPU 2's TTBR0_EL1 value to page 3. -/
private theorem walks4 :
    Walks pool4 0 0 (root2 &&& ADDR) 3 (Fence.poolTableDesc pool2 3 &&& ADDR) :=
  .down 0 _ (Fence.poolTableDesc pool2 1) 3 _ (by decide) (by decide) <|
    .down 1 _ (Fence.poolTableDesc pool2 2) 3 _ (by decide) (by decide) <|
      .down 2 _ (Fence.poolTableDesc pool2 3) 3 _ (by decide) (by decide) <|
        .here 3 _

/-- EL0 of CPU 2 may translate address 0 with `leaf1`, by a walk from its TTBR0_EL1 value; Arm's
rules give EL0 read and write through it, and the pool's table descriptors take no EL0 right
away. -/
example : Fetch .empty pool4 root2 asid2 0 leaf1 ∧ Arm.el0Page leaf1 = ⟨true, true, false⟩ ∧
    Arm.el0Table (Fence.poolTableDesc pool2 1) = false :=
  ⟨.walk_eq 0 _ 3 _ leaf1 (by decide) .root walks4 (by decide) (by decide) (by decide),
    by decide, by decide⟩

/-- Once the CPU has cached the leaf entry, it translates address 0 with `leaf1` even if the table
words now give nothing. -/
example :
    ∃ c, Fill .empty pool4 root2 asid2 c ∧ Fetch c (fun _ => some 0) root2 asid2 0 leaf1 :=
  ⟨_, .leaf _ 0 0 _ 3 _ leaf1 (page 0) .refl (by decide) .root walks4 (by decide) (by decide) rfl,
    .hit_eq ⟨asid2, page 0, 3, leaf1⟩ (by decide) (by decide) (by decide) (by decide)⟩

/-- A level 2 block with EL0 read and write, mapping 2 MiB at 0x20_0000, and a contiguous page at
0x1_0000. `Arm.el0Page` reads the block (bits 1:0 = 0b01) as giving nothing; the entries a CPU
caches give page 5 of the block the page descriptor at 0x20_5000 with the block's rights, and page
0x13 of the contiguous group the page at 0x1_3000. -/
example : Arm.el0Page 0x0060_0000_0020_0f41 = ⟨false, false, false⟩ ∧
    asPage 2 0x0060_0000_0020_0f41 5 = 0x0060_0000_0020_5f43 ∧
    Arm.el0Page (asPage 2 0x0060_0000_0020_0f41 5) = ⟨true, true, false⟩ ∧
    el0Rights 0x0060_0000_0020_0f41 = ⟨true, true, false⟩ ∧
    asPage 3 0x0070_0000_0001_0f43 0x13 = 0x0060_0000_0001_3f43 := by
  decide

/-- A cache that holds the walk entry for page 2 of `pool4` (the level 2 descriptor, which links the
leaf table) and nothing else. -/
private def staleCache : Cache := ⟨[], [⟨asid2, 2, 0, pool2 + 0x3000⟩]⟩

/-- The table words after the root entry was cleared: page 3 still holds `leaf1`, but the root
links nothing. -/
private def cleared (a : Word) : Option Word :=
  if a = pool2 + 0x3000 then some leaf1 else some 0

/-- A walk entry the CPU holds still links the leaf table after the root dropped it: EL0 can
translate address 0 with the old leaf through it. -/
example : Fetch staleCache cleared root2 asid2 0 leaf1 :=
  .walk_eq 3 (pool2 + 0x3000) 3 _ leaf1 (by decide)
    (.cached ⟨asid2, 2, 0, pool2 + 0x3000⟩ (by decide) (by decide)) (.here 3 _) (by decide)
    (by decide) (by decide)

/-- After TLBI VAE1IS for the page, it cannot. -/
example : ¬ Fetch (apply (.vae1is asid2 0) staleCache) cleared root2 asid2 0 leaf1 := by
  intro h
  obtain ⟨k, t, l, hw, _, hl, _⟩ := hw_va_fresh _ _ _ _ _ _ h
  cases hw with
  | here => simp [isLeaf] at hl
  | down _ _ td _ _ hrd htd _ =>
    have h0 : read cleared 0 0 (root2 &&& ADDR) = some 0 := by decide
    rw [h0] at hrd
    cases hrd
    exact absurd htd (by decide)

end Hw

end Wall
