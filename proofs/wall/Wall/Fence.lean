-- SPDX-License-Identifier: MIT
-- Copyright (C) 2026 unkernel contributors

import Wall.Lane

/-!
The lane's outer fence: what stage 2 maps (`stage2_maps` in `crates/wasmkernel-lane/src/vm.rs`, over
`HostLayout` in `layout.rs`), the TTBR1 tables for EL1 (`el1_table_words`), the fixed values of
TCR_EL1 and SCTLR_EL1 (`tcr`, `sctlr`), each CPU's ASID (`Runner::vcpu` in `vcpu.rs`) and the table
descriptors of the shadow pool (`Shadow::table_desc` in `shadow.rs`).

Addresses of the layout are natural numbers; descriptor and register values are 64-bit words.
-/

namespace Wall.Fence

/-! The host-only region (`layout.rs`). -/

def PAGE : Nat := 4096
/-- `UNIT`: stage 2 maps 16 KiB units only. -/
def UNIT : Nat := 16384
/-- `HOST_IPA`: the start of the host-only region. -/
def HOST_IPA : Nat := 2 ^ 32
/-- `IPA_LIMIT`: the VM's IPA size is 36 bits. -/
def IPA_LIMIT : Nat := 2 ^ 36
/-- `POOL_LEN`: the shadow pool reserved per CPU. -/
def POOL_LEN : Nat := 32 * 2 ^ 20
/-- `MAX_VCPUS`. -/
def MAX_VCPUS : Nat := 64

/-- The wasm memory lengths the lane accepts (`memory_len`): not empty, a whole number of 16 KiB
units, at most 4 GiB. -/
abbrev memoryOk (len : Nat) : Prop := 0 < len ∧ len ≤ HOST_IPA ∧ len % UNIT = 0

/-- Stage-2 rights of one mapping (`MapFlags`). -/
structure Flags where
  read : Bool
  write : Bool
  exec : Bool
  deriving DecidableEq, Repr, Inhabited

def Flags.rwx : Flags := ⟨true, true, true⟩
def Flags.rx : Flags := ⟨true, false, true⟩
def Flags.ro : Flags := ⟨true, false, false⟩
def Flags.rw : Flags := ⟨true, true, false⟩

/-- One stage-2 mapping, `[ipa, ipa + len)` with `flags`: a `Stage2Map`, or a `Slot` with its
`Rights` as stage 2 maps them (`stage2` in `vm.rs`: Rx is read and exec, Ro read, Rw read and
write). -/
structure Slot where
  ipa : Nat
  len : Nat
  flags : Flags
  deriving DecidableEq, Repr, Inhabited

/-- `HostLayout::stub`. -/
def stubSlot : Slot := ⟨HOST_IPA, UNIT, .rx⟩

/-- `HostLayout::tables`: four 4 KiB TTBR1 tables, padded to one unit. -/
def tablesSlot : Slot := ⟨HOST_IPA + UNIT, UNIT, .ro⟩

/-- `HostLayout::data`: CPU `cpu`'s data page. -/
def dataSlot (cpu : Nat) : Slot := ⟨HOST_IPA + 2 * UNIT + cpu * UNIT, UNIT, .rw⟩

/-- `HostLayout::pool`: CPU `cpu`'s shadow pool, in a layout of `cpus` CPUs. -/
def poolSlot (cpus cpu : Nat) : Slot :=
  ⟨HOST_IPA + (2 + cpus) * UNIT + cpu * POOL_LEN, POOL_LEN, .ro⟩

/-- `HostLayout::slots`: the stub, the EL1 tables, then every data page, then every pool. -/
def slots (cpus : Nat) : List Slot :=
  [stubSlot, tablesSlot] ++ (List.range cpus).map dataSlot ++ (List.range cpus).map (poolSlot cpus)

/-- `stage2_maps`: the wasm memory of `len` bytes at IPA 0, read, write and execute, then the
slots. `Vm::open` maps each; `Vm::remap` maps the first in place of the old memory. -/
def stage2 (len cpus : Nat) : List Slot := ⟨0, len, .rwx⟩ :: slots cpus

/-! The TTBR1 tables (`el1_table_words` in `vm.rs`). -/

/-- An EL1 address is its IPA in the upper half (T1SZ = 16). -/
def UPPER : Word := 0xffff_0000_0000_0000
def DESC : Word := 0b11
def AF : Word := 1 <<< 10
def SH_INNER : Word := 3 <<< 8
/-- AP = 10: read-only at EL1, nothing at EL0. -/
def AP_EL1_RO : Word := 0b10 <<< 6
/-- AP[1], bit 6: set, it gives EL0 access. -/
def AP1 : Word := 1 <<< 6
/-- Table descriptor: nothing below it for EL0 (APTable = 01) or executable at EL0 (UXNTable). -/
def TABLE_EL1_ONLY : Word := DESC ||| (1 <<< 60) ||| (0b01 <<< 61)

/-- The byte offset of `va`'s entry in its table at `level`, 0 being TTBR1's root here. -/
def el1Index (va : Word) (level : Nat) : Nat :=
  (((va >>> (12 + 9 * (3 - level))) &&& 511) * 8).toNat

/-- The leaves with their attributes: each stub page read-only and executable at EL1, each
read-write slot (the data pages) read-write at EL1. -/
def el1Leaves (cpus stubPages : Nat) : List (Nat × Word) :=
  (List.range stubPages).map (fun k => (stubSlot.ipa + k * PAGE, AP_EL1_RO ||| Lane.UXN)) ++
    ((slots cpus).filter (·.flags == .rw)).map fun s => (s.ipa, Lane.PXN ||| Lane.UXN)

/-- `el1_table_words`: (IPA, word) pairs of TTBR1's four tables in the tables slot, in the order
`write_el1_tables` stores them: one table descriptor in each of L0 to L2 for the 2 MiB block at
`HOST_IPA`, then one L3 leaf per stub page and data page.

`el1_table_words` refuses a layout whose leaves leave that block; for 1 to 64 CPUs and up to four
stub pages they all lie in it, and the Rust test checks that it gives words for every case. -/
def el1TableWords (cpus stubPages : Nat) : List (Nat × Word) :=
  let t := tablesSlot.ipa
  let va := UPPER ||| BitVec.ofNat 64 HOST_IPA
  (List.range 3).map (fun l =>
      (t + l * PAGE + el1Index va l, BitVec.ofNat 64 (t + (l + 1) * PAGE) ||| TABLE_EL1_ONLY)) ++
    (el1Leaves cpus stubPages).map fun (ipa, attrs) =>
      (t + 3 * PAGE + el1Index (UPPER ||| BitVec.ofNat 64 ipa) 3,
        BitVec.ofNat 64 ipa ||| attrs ||| DESC ||| AF ||| SH_INNER)

/-! TTBR0: the shadow pool's table descriptors and the ASIDs. -/

/-- `Shadow::table_desc`: the table descriptor for page `page` of a pool at `poolIpa`, its IPA
with the type bits 0b11. -/
def poolTableDesc (poolIpa : Word) (page : Nat) : Word :=
  (poolIpa + BitVec.ofNat 64 page * 4096) ||| Lane.TYPE

/-- The ASID of CPU `cpu` (`ttbr0` in vcpu.rs: `index + 1`, in TTBR0 bits 48 and up). Both vCPUs
of the CPU use it: the exit vCPU and, in ring mode, the ring vCPU run with the same TTBR0. -/
def asid (cpu : Nat) : Nat := cpu + 1

/-- `ttbr0` in vcpu.rs for CPU `cpu` of `cpus`: the root of its shadow, which is the first page of
its pool (`Runner::new` gives the shadow the pool at `HostLayout::pool`), with its ASID in bits 48
and up. -/
def ttbr0 (cpus cpu : Nat) : Word :=
  BitVec.ofNat 64 (poolSlot cpus cpu).ipa ||| (BitVec.ofNat 64 (asid cpu) <<< 48)

/-- The two vCPUs of a CPU: the exit vCPU, and the ring vCPU ring mode adds. -/
inductive Vcpu
  | exit
  | ring
  deriving DecidableEq, Repr

/-- The TTBR0_EL1 vCPU `v` of CPU `cpu` runs with: `ttbr0` for both (`start_ring` in vcpu.rs builds
the ring vCPU's with `ttbr0` too). -/
def vcpuTtbr0 (cpus cpu : Nat) (_v : Vcpu) : Word := ttbr0 cpus cpu

/-- TTBR1_EL1 as `fixed_registers` in vm.rs sets it: the first page of the tables slot. -/
def ttbr1 : Word := BitVec.ofNat 64 tablesSlot.ipa

/-! The system registers the lane writes (`tcr` and `sctlr` in `vm.rs`). -/

/-- What the probe reads of the host CPU that the two registers depend on (`HostCpu`; `dze` is
`HostCpu::dze`). -/
structure Features where
  asid16 : Bool
  e0pd : Bool
  pan : Bool
  dze : Bool
  deriving DecidableEq, Repr

/-- `tcr`: T0SZ = T1SZ = 16, 4 KiB granules, inner shareable write-back walks for both halves,
IPS 36 bits, AS with 16-bit ASIDs, TBI0 = 1, TBI1 = 0, HA = HD = 0, E0PD1 with FEAT_E0PD. -/
def tcr (f : Features) : Word :=
  let walk : Word := 1 ||| (1 <<< 2) ||| (3 <<< 4)
  let v : Word := 16 ||| (walk <<< 8) ||| (16 <<< 16) ||| (walk <<< 24) ||| (2 <<< 30) |||
    (1 <<< 32) ||| (1 <<< 37)
  let v := if f.asid16 then v ||| (1 <<< 36) else v
  if f.e0pd then v ||| (1 <<< 56) else v

/-- `sctlr`: M, C, I, EOS, TSCXT, EIS, UCI, nTLSMD, LSMAOE; DZE with kwemu's DC ZVA block; SPAN
without FEAT_PAN. -/
def sctlr (f : Features) : Word :=
  let v : Word := 1 ||| (1 <<< 2) ||| (1 <<< 11) ||| (1 <<< 12) ||| (1 <<< 20) ||| (1 <<< 22) |||
    (1 <<< 26) ||| (1 <<< 28) ||| (1 <<< 29)
  let v := if f.dze then v ||| (1 <<< 14) else v
  if !f.pan then v ||| (1 <<< 23) else v

/-- The `width`-bit field of `v` at bit `lo`. -/
def field (v : Word) (lo width : Nat) : Nat :=
  ((v >>> lo) &&& ((1 <<< width) - 1)).toNat

/-- The TCR_EL1 values the wall's claims hold for, on a host with features `f`.

Arm ARM (DDI 0487), the TCR_EL1 register description, and "The AArch64 Virtual Memory System
Architecture" (translation table walks, "Memory access control", "Hardware updates to the
translation tables", "Address tagging"):

- T0SZ = 16 (bits 5:0) and T1SZ = 16 (bits 21:16): 48-bit halves, so both walks start at level 0
  as the shadow's and the TTBR1 tables do, and an address outside both halves faults.
- EPD0 = 0 (bit 7) and EPD1 = 0 (bit 23): a TLB miss walks the tables the lane wrote, the walks the
  model describes.
- IRGN0 = ORGN0 = 01, SH0 = 11 (bits 13:8), and the same for TTBR1 (bits 29:24): walks are inner
  shareable write-back, so the walker reads the table words the host stored through its cacheable
  mapping.
- TG0 = 00 (bits 15:14) and TG1 = 10 (bits 31:30): 4 KiB granules, the shadow's and the TTBR1
  tables' format.
- A1 = 0 (bit 22): the ASID comes from TTBR0, where each CPU has its own.
- IPS from 36 to 48 bits (bits 34:32, 001 to 101): stage 1 reaches the pools and tables, which end
  at or below 2^36, and no more than the 48-bit descriptor formats encode.
- AS (bit 36) set exactly when the CPU has 16-bit ASIDs: AS is RES0 without them; the lane's ASIDs,
  at most 64, fit either size.
- TBI0 = 1 (bit 37): an EL0 address translates as its untagged address, bits 55 to 0, the form the
  inner wall is stated in.
- TBI1 = 0 (bit 38): in the upper half the top byte counts, so TTBR1 translates only addresses whose
  bits 63 to 48 are all ones, and any other address with bit 55 set faults.
- HA = HD = 0 (bits 39, 40): the walker never writes a descriptor (the pool and the tables are
  read-only at stage 2); AF = 0 faults and DBM is ignored.
- HPD0 = HPD1 = 0 (bits 41, 42): APTable and UXNTable count, so the TTBR1 table descriptors take
  every EL0 right away below them.
- DS = 0 (bit 59): descriptor bits 9:8 are shareability and output addresses end at bit 47, the
  formats the model decodes.

These are conditions on TCR_EL1 alone, not the whole condition. TCR2_EL1, PIR_EL1, PIRE0_EL1,
POR_EL1, POR_EL0 and SCTLR2_EL1 also bear on what AP and UXN mean, and Hypervisor.framework gives
the lane no access to them; they are assumed without effect: effective TCR2_EL1 = 0, so no
permission indirection and no permission overlays. -/
def tcrOk (f : Features) (v : Word) : Bool :=
  field v 0 6 == 16 && field v 7 1 == 0 &&
    field v 8 2 == 0b01 && field v 10 2 == 0b01 && field v 12 2 == 0b11 &&
    field v 14 2 == 0b00 && field v 16 6 == 16 && field v 22 1 == 0 && field v 23 1 == 0 &&
    field v 24 2 == 0b01 && field v 26 2 == 0b01 && field v 28 2 == 0b11 &&
    field v 30 2 == 0b10 && 1 ≤ field v 32 3 && field v 32 3 ≤ 5 &&
    (field v 36 1 == 1) == f.asid16 && field v 37 1 == 1 && field v 38 1 == 0 &&
    field v 39 1 == 0 && field v 40 1 == 0 && field v 41 1 == 0 && field v 42 1 == 0 &&
    field v 59 1 == 0

/-- The SCTLR_EL1 values the wall's claims hold for.

Arm ARM (DDI 0487), the SCTLR_EL1 register description, and "The AArch64 Virtual Memory System
Architecture" ("Memory access control", translation table walks):

- M = 1 (bit 0): stage 1 translates EL0's addresses; with M = 0 they would be IPAs and reach every
  slot stage 2 maps.
- C = 1 (bit 2): stage 1 table walks are cacheable (C = 0 makes them non-cacheable), so with TCR's
  walk attributes the walker reads what the host stored.
- WXN = 0 (bit 19): AP and UXN mean what `Arm.el0Page` reads (a writable page stays executable, as
  in kwemu).
- EE = 0 (bit 25): table walks read descriptors little-endian, as the host writes them.

The other bits the lane sets do not change what EL0 can reach: DZE lets EL0 run DC ZVA, which
needs write permission like a store; UCI lets EL0 clean and invalidate caches by address, which
changes no memory contents (EL0 can never run DC IVAC); SPAN and the context-synchronization bits
concern EL1 (the stub, which issues its own ISB before ERET). -/
def sctlrOk (v : Word) : Bool :=
  field v 0 1 == 1 && field v 2 1 == 1 && field v 19 1 == 0 && field v 25 1 == 0

end Wall.Fence
