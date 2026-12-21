-- SPDX-License-Identifier: MIT
-- Copyright (C) 2026 unkernel contributors

import WallVectors.Basic
import Wall.Fence

/-!
`fence.txt`: for every CPU count 1 to 64, the stage-2 map list and the TTBR1 table words the model
gives; for every combination of host features, the TCR_EL1 and SCTLR_EL1 values; for a list of
memory lengths around the edges, whether `memoryOk` accepts them.
-/

namespace Wall.Vectors.Fence

open Wall Wall.Vectors Wall.Fence

/-- The seed: "fenc" in ASCII. -/
def seed : Word := 0x66656e63

def cpuCounts : List Nat := (List.range MAX_VCPUS).map (· + 1)

/-- Three memory lengths: 16 KiB, 4 GiB, and one drawn `16 KiB * (1 + d % 2^18)`. -/
def lens : StateM Word (List Nat) := do
  let d ← rand
  return [UNIT, HOST_IPA, (0x4000 * (1 + d % 0x40000)).toNat]

/-- Each CPU count with its three memory lengths, drawn in CPU-count order. -/
def stage2Cases : List (Nat × Nat) :=
  (Id.run ((cpuCounts.mapM fun c => do return (← lens).map (c, ·)).run' seed)).flatten

/-- The CPU counts and stub sizes whose lists are also written out in full, the stage-2 lists
with a 4 GiB memory. -/
def fullCpus : List Nat := [1, MAX_VCPUS]
def fullStubPages : List Nat := [1, 4]

def stubPageCounts : List Nat := [1, 2, 3, 4]

def flagsText (f : Flags) : String :=
  String.ofList [if f.read then 'r' else '-', if f.write then 'w' else '-',
    if f.exec then 'x' else '-']

def flagsWord (f : Flags) : Word :=
  (if f.read then 1 else 0) ||| (if f.write then 2 else 0) ||| (if f.exec then 4 else 0)

def bit (b : Bool) : String := if b then "1" else "0"

/-- FNV-1a 64 over each map's IPA, length and flags word. -/
def stage2Hash (maps : List Slot) : Word :=
  fnv1a64 (maps.flatMap fun s => [BitVec.ofNat 64 s.ipa, BitVec.ofNat 64 s.len, flagsWord s.flags])

/-- FNV-1a 64 over each word's IPA, then the word. -/
def el1Hash (words : List (Nat × Word)) : Word :=
  fnv1a64 (words.flatMap fun (ipa, w) => [BitVec.ofNat 64 ipa, w])

def nat64 (n : Nat) : String := hex64 (BitVec.ofNat 64 n)

/-- FNV-1a 64 over the TTBR0 of each CPU, CPU 0 first. -/
def ttbrHash (cpus : Nat) : Word :=
  fnv1a64 ((List.range cpus).map (ttbr0 cpus))

/-- Every combination of the four features, `asid16` the most significant. -/
def features : List Features :=
  (List.range 16).map fun i =>
    { asid16 := i &&& 8 != 0, e0pd := i &&& 4 != 0, pan := i &&& 2 != 0, dze := i &&& 1 != 0 }

/-- Memory lengths around each edge of `memoryOk`: empty, not whole 16 KiB units, 4 GiB. -/
def memoryLens : List Nat :=
  [0, PAGE, 2 * PAGE, 3 * PAGE, UNIT, UNIT + PAGE, 2 * UNIT, 2 ^ 29, 2 ^ 30,
   HOST_IPA - UNIT, HOST_IPA - PAGE, HOST_IPA, HOST_IPA + PAGE, HOST_IPA + UNIT, 2 ^ 33,
   IPA_LIMIT, 2 ^ 63, 2 ^ 64 - UNIT, 2 ^ 64 - PAGE]

/-- One case: what its line says, and its `--dump` text. -/
inductive Case
  | stage2 (cpus len : Nat)
  | stage2Map (cpus len i : Nat)
  | el1 (cpus stubPages : Nat)
  | el1Word (cpus stubPages i : Nat)
  | regs (f : Features)
  | ttbr (cpus : Nat)
  | ttbr0 (cpus cpu : Nat)
  | memory (len : Nat)

def cases : Array Case :=
  let stage2s := stage2Cases.map fun (c, len) => Case.stage2 c len
  let maps := fullCpus.flatMap fun c =>
    (List.range (stage2 HOST_IPA c).length).map (Case.stage2Map c HOST_IPA)
  let el1s := cpuCounts.flatMap fun c => stubPageCounts.map (Case.el1 c)
  let words := fullCpus.flatMap fun c => fullStubPages.flatMap fun k =>
    (List.range (el1TableWords c k).length).map (Case.el1Word c k)
  let ttbrs := cpuCounts.map Case.ttbr
  let roots := fullCpus.flatMap fun c => (List.range c).map (Case.ttbr0 c)
  (stage2s ++ maps ++ el1s ++ words ++ features.map Case.regs ++ ttbrs ++ roots ++
    memoryLens.map Case.memory).toArray

/-- `stage2 <cpus> <len> <n> <hash>`, `stage2-map <cpus> <len> <i> <ipa> <size> <flags>`,
`el1 <cpus> <stub-pages> <n> <hash>`, `el1-word <cpus> <stub-pages> <i> <ipa> <word>`,
`regs <asid16> <e0pd> <pan> <dze> <tcr> <sctlr>`, `ttbr <cpus> <ttbr1> <hash>`,
`ttbr0 <cpus> <cpu> <ttbr0>`, `memory <len> <ok>`. -/
def caseLine : Case → String
  | .stage2 c len =>
    let m := stage2 len c
    " ".intercalate ["stage2", toString c, nat64 len, toString m.length, hex64 (stage2Hash m)]
  | .stage2Map c len i =>
    let s := (stage2 len c)[i]!
    " ".intercalate ["stage2-map", toString c, nat64 len, toString i, nat64 s.ipa, nat64 s.len,
      flagsText s.flags]
  | .el1 c k =>
    let w := el1TableWords c k
    " ".intercalate ["el1", toString c, toString k, toString w.length, hex64 (el1Hash w)]
  | .el1Word c k i =>
    let (ipa, w) := (el1TableWords c k)[i]!
    " ".intercalate ["el1-word", toString c, toString k, toString i, nat64 ipa, hex64 w]
  | .regs f =>
    " ".intercalate ["regs", bit f.asid16, bit f.e0pd, bit f.pan, bit f.dze, hex64 (tcr f),
      hex64 (sctlr f)]
  | .ttbr c => " ".intercalate ["ttbr", toString c, hex64 ttbr1, hex64 (ttbrHash c)]
  | .ttbr0 c i => " ".intercalate ["ttbr0", toString c, toString i, hex64 (ttbr0 c i)]
  | .memory len => " ".intercalate ["memory", nat64 len, bit (decide (memoryOk len))]

/-- Cases start on line 2, after the header. -/
def firstLine : Nat := 2

def lines (_ : Unit) : Array String :=
  #[header "fence" seed] ++ cases.map caseLine

def mapText (s : Slot) : String :=
  s!"[{nat64 s.ipa}, {nat64 (s.ipa + s.len)}) {flagsText s.flags}"

/-- Where a TTBR1 word lies: the table page (level 0 to 3) of the tables slot. -/
def wordText (p : Nat × Word) : String :=
  let level := (p.1 - tablesSlot.ipa) / PAGE
  s!"L{level} {nat64 p.1}: {hex64 p.2} oa {hex64 (p.2 &&& Lane.OA)} bits 59-63 {hex64 (p.2 >>> 59)}"

/-- The register fields `tcrOk` and `sctlrOk` read (and E0PD1): name, lowest bit, width. -/
def tcrFields : List (String × Nat × Nat) :=
  [("T0SZ", 0, 6), ("EPD0", 7, 1), ("IRGN0", 8, 2), ("ORGN0", 10, 2), ("SH0", 12, 2),
   ("TG0", 14, 2), ("T1SZ", 16, 6), ("A1", 22, 1), ("EPD1", 23, 1), ("IRGN1", 24, 2),
   ("ORGN1", 26, 2), ("SH1", 28, 2), ("TG1", 30, 2), ("IPS", 32, 3), ("AS", 36, 1),
   ("TBI0", 37, 1), ("TBI1", 38, 1), ("HA", 39, 1), ("HD", 40, 1), ("HPD0", 41, 1), ("HPD1", 42, 1),
   ("E0PD1", 56, 1), ("DS", 59, 1)]

def sctlrFields : List (String × Nat × Nat) :=
  [("M", 0, 1), ("C", 2, 1), ("WXN", 19, 1), ("EE", 25, 1)]

def fieldsText (v : Word) (fs : List (String × Nat × Nat)) : String :=
  " ".intercalate (fs.map fun (name, lo, width) => s!"{name} {field v lo width}")

/-- The two registers, each field the claims read, and the verdicts of `tcrOk` and `sctlrOk`. -/
def regsText (f : Features) : List String :=
  let t := tcr f
  let s := sctlr f
  [s!"features: asid16 {bit f.asid16} e0pd {bit f.e0pd} pan {bit f.pan} dze {bit f.dze}",
   s!"TCR_EL1 {hex64 t}: tcrOk {bit (tcrOk f t)}", "  " ++ fieldsText t tcrFields,
   s!"SCTLR_EL1 {hex64 s}: sctlrOk {bit (sctlrOk s)}", "  " ++ fieldsText s sctlrFields]

def ttbr0Text (cpus cpu : Nat) : String :=
  let t := ttbr0 cpus cpu
  s!"CPU {cpu}: {hex64 t} base {hex64 (t &&& Lane.OA)} ASID {(t >>> 48).toNat}"

def dumpCase : Case → List String
  | .stage2 c len => s!"stage-2 maps for {c} CPUs and a {len}-byte memory:" ::
    (stage2 len c).map mapText
  | .stage2Map c len i => [s!"stage-2 map {i} for {c} CPUs and a {len}-byte memory:",
    mapText (stage2 len c)[i]!]
  | .el1 c k => s!"TTBR1 words for {c} CPUs and {k} stub page(s), in store order:" ::
    (el1TableWords c k).map wordText
  | .el1Word c k i => [s!"TTBR1 word {i} for {c} CPUs and {k} stub page(s):",
    wordText (el1TableWords c k)[i]!]
  | .regs f => regsText f
  | .ttbr c => s!"TTBR1 {hex64 ttbr1}; TTBR0 of each of {c} CPUs (base, ASID):" ::
    (List.range c).map (ttbr0Text c)
  | .ttbr0 c i => [s!"TTBR0 of CPU {i} of {c}:", ttbr0Text c i]
  | .memory len => [s!"a memory of {len} bytes: memoryOk {bit (decide (memoryOk len))}",
    s!"  not empty {bit (decide (0 < len))}, at most 4 GiB {bit (decide (len ≤ HOST_IPA))}, " ++
      s!"whole 16 KiB units {bit (decide (len % UNIT = 0))}"]

def dump (id : String) : Except String String := do
  let some line := id.toNat? | throw s!"fence.txt: case ids are line numbers, not {id}"
  let some c := if line < firstLine then none else cases[line - firstLine]?
    | throw s!"fence.txt: no case on line {line}"
  return "\n".intercalate (s!"fence.txt line {line}" :: dumpCase c)

end Wall.Vectors.Fence

namespace Wall.Vectors

def fence : VectorFile :=
  { name := "fence.txt", lines := Fence.lines, dump := Fence.dump }

end Wall.Vectors
