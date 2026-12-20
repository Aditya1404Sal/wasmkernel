-- SPDX-License-Identifier: MIT
-- Copyright (C) 2026 unkernel contributors

import Wall.Arm
import Wall.Fence

/-!
What the CPU may keep in its TLBs and walk caches for the lane's EL1&0 translation regime, what EL0
may use of it, and what the three TLB maintenance instructions the stub issues take out of it. Read
from the Arm Architecture Reference Manual for A-profile (DDI 0487), chapter "The AArch64 Virtual
Memory System Architecture" (sections "Translation table descriptor formats", "Translation table
walks", "Address tagging", "Translation Lookaside Buffers (TLBs)" and "TLB maintenance
requirements"), and chapter "The A64 System Instruction Class" (section "A64 System instructions for
TLB maintenance"), for the configuration the lane uses: TTBR0_EL1 with T0SZ = 16 and a 4 KiB granule
(walks start at level 0; four levels; 48-bit addresses), TBI0 = 1, DS = 0, and the ASID from
TTBR0_EL1.

The model gives the CPU at least the freedom Arm gives it, so that what the model says no TLB
holds, no TLB holds:

- The CPU may add, at any time while the vCPU runs, any entry a walk of the current table words
  allows, starting from the root or from a walk entry it already holds (`Fill`). It may also cache
  entries Arm forbids it to cache (descriptors with AF = 0, or with an output address too large),
  which only adds entries.
- No entry leaves the model's cache on its own. A real TLB may evict any entry at any time; that
  only takes translations away.
- A TLBI removes only what Arm says it removes (`apply`).

One cache stands for every TLB and walk cache of the inner shareable domain that holds entries of
this VM (the current VMID): the stub issues only the inner shareable forms, which reach all of them,
and Hypervisor.framework may run a vCPU on any core of that domain.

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
level 0, VA[55:30] at level 1, VA[55:21] at level 2 and VA[55:12] (the page) at level 3. -/
def prefixAt (va : Word) (level : Nat) : Word := page va >>> (9 * (3 - level))

/-- The index of `va` in a table of `level`: VA[47:39], VA[38:30], VA[29:21] or VA[20:12].

Arm ARM (DDI 0487), "Translation table walks" (4 KiB granule: 9 bits of the address resolved per
level, 8-byte descriptors). -/
def index (va : Word) (level : Nat) : Word := prefixAt va level &&& 511

/-- The descriptor the walker reads for `va` in the table at `table` of `level`. -/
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

/-- Whether a leaf descriptor is global (nG = 0). -/
def global (d : Word) : Bool := d &&& NG == 0

/-- How many low bits of the page number one cached entry for a leaf `d` found at `level` spans:
none for a page, 9 for a level 2 block, 18 for a level 1 block, and 4 more with the Contiguous bit
(`CONTIGUOUS`). -/
def span (level : Nat) (d : Word) : Nat :=
  9 * (3 - level) + (if d &&& CONTIGUOUS != 0 then 4 else 0)

/-- A leaf entry: the CPU may translate page `vpn` with descriptor `desc`, for ASID `asid` (and
for every ASID if `desc` is global).

Arm ARM (DDI 0487), "Translation Lookaside Buffers (TLBs)": a TLB entry holds the translation of a
walk that ended in a block or page descriptor, tagged with the VMID and, for a non-global entry,
the ASID. An entry from a block or a contiguous group covers the whole block or group; the model
keeps one entry per page of it, which matches no address the one entry would not. -/
structure LeafEntry where
  asid : Word
  vpn : Word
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

/-- Whether a walk for `va` with `asid` may start below walk entry `w`. -/
def WalkEntry.covers (w : WalkEntry) (asid va : Word) : Bool :=
  w.asid == asid && w.vaPrefix == prefixAt va w.level

/-- What the TLBs and walk caches of the inner shareable domain hold for the VM. -/
structure Cache where
  leaves : List LeafEntry
  walks : List WalkEntry
  deriving DecidableEq, Repr

def Cache.empty : Cache := ⟨[], []⟩

/-- `Walks pool va k t k' t'`: from the table at `t` of level `k`, the walk for `va` follows valid
table descriptors down to the table at `t'` of level `k'`. -/
inductive Walks (pool : Word → Option Word) (va : Word) : Nat → Word → Nat → Word → Prop
  | here (k : Nat) (t : Word) : Walks pool va k t k t
  | down (k : Nat) (t td : Word) (k' : Nat) (t' : Word) :
      read pool va k t = some td → isTable k td = true →
      Walks pool va (k + 1) (td &&& ADDR) k' t' → Walks pool va k t k' t'

/-- Where a walk for `va` with `asid` may start: at the root, at level 0, or below a walk entry the
CPU holds for `asid` and `va`. -/
inductive Start (c : Cache) (root asid va : Word) : Nat → Word → Prop
  | root : Start c root asid va 0 root
  | cached (w : WalkEntry) : w ∈ c.walks → w.covers asid va = true →
      Start c root asid va (w.level + 1) w.table

/-- `Fetch c pool root asid va d`: EL0, running with TTBR0_EL1 = `root` and `asid`, may translate
`va` with descriptor `d`: from a leaf entry the CPU holds, or by a walk that starts at the root or
below a walk entry the CPU holds and reads the table words as they are now.

Arm ARM (DDI 0487), "Translation Lookaside Buffers (TLBs)" and "Translation table walks". When more
than one entry matches `va`, `Fetch` relates `va` to each of them; what else Arm allows then (a TLB
conflict abort, and CONSTRAINED UNPREDICTABLE results for a change made without break-before-make)
is not modelled. `d` is the leaf descriptor itself: the table descriptors on the way can only take
EL0 rights away (`Arm.el0Table`), so for a page descriptor `d`, `Arm.el0Page d` bounds what EL0 can
do through it. -/
inductive Fetch (c : Cache) (pool : Word → Option Word) (root asid va : Word) : Word → Prop
  | hit (e : LeafEntry) : inRange va = true → e ∈ c.leaves → e.usable asid va = true →
      Fetch c pool root asid va e.desc
  | walk (k : Nat) (t : Word) (k' : Nat) (t' d : Word) : inRange va = true →
      Start c root asid va k t → Walks pool va k t k' t' →
      read pool va k' t' = some d → isLeaf k' d = true → Fetch c pool root asid va d

/-- `Fill c pool root asid c'`: while the vCPU runs with TTBR0_EL1 = `root` and `asid`, the CPU may
turn cache `c` into `c'` by adding entries, one at a time, each from a walk of the words as they
are (for any address, from any start the CPU holds, entries added before included): a walk entry
for a valid table descriptor the walk reads, or a leaf entry for the block or page descriptor it
ends in, for any page that descriptor's entry covers.

Arm ARM (DDI 0487), "Translation Lookaside Buffers (TLBs)" (the CPU may walk and cache at any time,
speculatively too) and "TLB maintenance requirements" (a translation table entry that gives a
Translation fault, an Address size fault or an Access flag fault is never held in a TLB): an entry
is added only for a descriptor that is valid at its level (`isTable`, `isLeaf`). Invalid entries are
never cached, so a newly stored valid descriptor needs no TLBI to be seen, only the barriers. -/
inductive Fill (c : Cache) (pool : Word → Option Word) (root asid : Word) : Cache → Prop
  | refl : Fill c pool root asid c
  | leaf (c₁ : Cache) (va : Word) (k : Nat) (t : Word) (k' : Nat) (t' d vpn : Word) :
      Fill c pool root asid c₁ → inRange va = true → Start c₁ root asid va k t →
      Walks pool va k t k' t' → read pool va k' t' = some d → isLeaf k' d = true →
      vpn >>> span k' d = page va >>> span k' d →
      Fill c pool root asid { c₁ with leaves := ⟨asid, vpn, d⟩ :: c₁.leaves }
  | table (c₁ : Cache) (va : Word) (k : Nat) (t : Word) (k' : Nat) (t' td : Word) :
      Fill c pool root asid c₁ → inRange va = true → Start c₁ root asid va k t →
      Walks pool va k t k' t' → read pool va k' t' = some td → isTable k' td = true →
      Fill c pool root asid
        { c₁ with walks := ⟨asid, k', prefixAt va k', td &&& ADDR⟩ :: c₁.walks }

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

end Hw

/-! The three TLBIs. -/

/-- TLBI VMALLE1IS leaves the cache empty: no leaf or walk entry of any ASID, global ones
included. -/
theorem hw_vmall_empties (c : Hw.Cache) : Hw.apply .vmalle1is c = Hw.Cache.empty := rfl

/-- A cache that holds a leaf entry and a walk entry. -/
example : Hw.apply .vmalle1is ⟨[⟨1, 0, 0x0060_0000_0000_1f43⟩], [⟨1, 2, 0, 0x1_0000_3000⟩]⟩ =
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
        ⟨[⟨1, 0, 0x0060_0000_0000_1f43⟩, ⟨2, 0, 0x0060_0000_0000_1f43⟩,
          ⟨1, 0, 0x0060_0000_0000_1743⟩], [⟨1, 2, 0, 0x1_0000_3000⟩]⟩ =
      ⟨[⟨2, 0, 0x0060_0000_0000_1f43⟩, ⟨1, 0, 0x0060_0000_0000_1743⟩], []⟩ := by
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
        ⟨[⟨1, 0, 0x0060_0000_0000_1f43⟩, ⟨1, 1, 0x0060_0000_0000_2f43⟩,
          ⟨2, 0, 0x0060_0000_0000_1743⟩], [⟨1, 2, 0, 0x1_0000_3000⟩, ⟨2, 2, 0, 0x1_0000_3000⟩]⟩ =
      ⟨[⟨1, 1, 0x0060_0000_0000_2f43⟩], [⟨2, 2, 0, 0x1_0000_3000⟩]⟩ := by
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
range holds `va` leaves EL0 only a walk from the root: every `Fetch` of `va` is one. -/
theorem fetch_from_root {c : Cache} {pool : Word → Option Word} {root asid va d : Word}
    (hl : ∀ e ∈ c.leaves, e.usable asid va = false) (hw : ∀ w ∈ c.walks, w.covers asid va = false)
    (h : Fetch c pool root asid va d) :
    ∃ k t, Walks pool va 0 root k t ∧ read pool va k t = some d ∧ isLeaf k d = true := by
  cases h with
  | hit e _ he hu => simp [hl e he] at hu
  | walk k t k' t' d _ hs hws hr hleaf =>
    cases hs with
    | root => exact ⟨k', t', hws, hr, hleaf⟩
    | cached w hw' hc => simp [hw w hw'] at hc

end Hw

/-- After TLBI VAE1IS for `asid` and `va`, EL0 with `asid` translates `va` only by a walk from the
root, of the table words as they are: no leaf entry and no walk entry from before is left for it. -/
theorem hw_va_fresh (pool : Word → Option Word) (root asid va d : Word) (c : Hw.Cache)
    (h : Hw.Fetch (Hw.apply (.vae1is asid va) c) pool root asid va d) :
    ∃ k t, Hw.Walks pool va 0 root k t ∧ Hw.read pool va k t = some d ∧ Hw.isLeaf k d = true :=
  Hw.fetch_from_root (hw_va_removes asid va c).1 (hw_va_removes asid va c).2 h

/-! Examples: the model's walks and fills on a small pool. -/

namespace Hw

/-- The shadow leaf of layer 1's examples (PTE `0x4d7`): page 0x1000, EL0 read and write, no EL0
execute. -/
private def leaf1 : Word := 0x0060_0000_0000_1f43

/-- A pool at IPA 2^32 whose pages 0 to 3 make the walk of address 0: page 0 (the root) links
page 1, page 1 links page 2, page 2 links page 3 (`Fence.poolTableDesc`), and page 3 holds `leaf1`.
Every other word is 0. -/
private def pool4 (a : Word) : Option Word :=
  if a = 0x1_0000_0000 then some (Fence.poolTableDesc 0x1_0000_0000 1)
  else if a = 0x1_0000_1000 then some (Fence.poolTableDesc 0x1_0000_0000 2)
  else if a = 0x1_0000_2000 then some (Fence.poolTableDesc 0x1_0000_0000 3)
  else if a = 0x1_0000_3000 then some leaf1
  else some 0

/-- The walk of address 0 in `pool4`, from the root to page 3. -/
private theorem walks4 :
    Walks pool4 0 0 0x1_0000_0000 3 (Fence.poolTableDesc 0x1_0000_0000 3 &&& ADDR) :=
  .down 0 _ (Fence.poolTableDesc 0x1_0000_0000 1) 3 _ (by decide) (by decide) <|
    .down 1 _ (Fence.poolTableDesc 0x1_0000_0000 2) 3 _ (by decide) (by decide) <|
      .down 2 _ (Fence.poolTableDesc 0x1_0000_0000 3) 3 _ (by decide) (by decide) <|
        .here 3 _

/-- EL0 with ASID 1 may translate address 0 with `leaf1`, by a walk from the root; Arm's rules give
EL0 read and write through it, and the pool's table descriptors take no EL0 right away. -/
example : Fetch .empty pool4 0x1_0000_0000 1 0 leaf1 ∧ Arm.el0Page leaf1 = ⟨true, true, false⟩ ∧
    Arm.el0Table (Fence.poolTableDesc 0x1_0000_0000 1) = false :=
  ⟨.walk 0 _ 3 _ _ (by decide) .root walks4 (by decide) (by decide), by decide, by decide⟩

/-- Once the CPU has cached the leaf entry, it translates address 0 with `leaf1` even if the table
words now give nothing. -/
example :
    ∃ c, Fill .empty pool4 0x1_0000_0000 1 c ∧ Fetch c (fun _ => some 0) 0x1_0000_0000 1 0 leaf1 :=
  ⟨_, .leaf _ 0 0 _ 3 _ leaf1 (page 0) .refl (by decide) .root walks4 (by decide) (by decide) rfl,
    .hit ⟨1, page 0, leaf1⟩ (by decide) (by decide) (by decide)⟩

/-- A cache that holds the walk entry for page 2 of `pool4` (the level 2 descriptor, which links the
leaf table) and nothing else. -/
private def staleCache : Cache := ⟨[], [⟨1, 2, 0, 0x1_0000_3000⟩]⟩

/-- The table words after the root entry was cleared: page 3 still holds `leaf1`, but the root
links nothing. -/
private def cleared (a : Word) : Option Word :=
  if a = 0x1_0000_3000 then some leaf1 else some 0

/-- A walk entry the CPU holds still links the leaf table after the root dropped it: EL0 can
translate address 0 with the old leaf through it. -/
example : Fetch staleCache cleared 0x1_0000_0000 1 0 leaf1 :=
  .walk 3 0x1_0000_3000 3 _ _ (by decide) (.cached ⟨1, 2, 0, 0x1_0000_3000⟩ (by decide) (by decide))
    (.here 3 _) (by decide) (by decide)

/-- After TLBI VAE1IS for the page, it cannot. -/
example : ¬ Fetch (apply (.vae1is 1 0) staleCache) cleared 0x1_0000_0000 1 0 leaf1 := by
  intro h
  obtain ⟨k, t, hw, hr, _⟩ := hw_va_fresh _ _ _ _ _ _ h
  cases hw with
  | here => exact absurd hr (by decide)
  | down _ _ td _ _ hrd htd _ =>
    have h0 : read cleared 0 0 0x1_0000_0000 = some 0 := by decide
    rw [h0] at hrd
    cases hrd
    exact absurd htd (by decide)

end Hw

end Wall
