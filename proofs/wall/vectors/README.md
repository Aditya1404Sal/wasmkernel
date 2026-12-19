# Wall vectors

The Lean model in `proofs/wall/` writes these files with `lake exe wall-vectors` (run from
`proofs/wall/`); they are committed, so the Rust tests in `crates/wasmkernel-lane/src/wall.rs`
(every host) and `src/vm.rs` (arm64 macOS, where that module builds) replay them with no Lean
installed. Do not edit them by hand: change the model, run `lake exe wall-vectors`,
and commit the files with the change. `lake exe wall-vectors --check` fails if a file is not what the
model writes.

## Every file

- Text with LF line ends, one case per line, fields separated by one space.
- Line 1 is the header: `# format <version> kind <kind> seed <seed>`. The format version changes when
  a line format changes; the seed is the SplitMix64 seed of the file's random cases.
- Other lines that start with `#` are comments; the readers skip them.
- A word is `0x` and 16 lowercase hex digits; a count is a decimal number.
- Random cases come from SplitMix64 (`Wall.SplitMix64.next` in `Wall/Basic.lean`), started at the
  header's seed; each output is one draw.
- `lake exe wall-vectors --dump <file> <case-id>` prints the full state of one case; each file says
  what its case ids are.

## `selftest.txt`

Checks the plumbing: the Rust reader and the Rust FNV-1a 64 against the Lean ones
(`Wall.fnv1a64`), which later files use to hash whole states. Test: `wall_selftest_fnv`.

```text
fnv <n> <w1> ... <wn> <hash>
```

- `hash` is FNV-1a 64 (offset basis `0xcbf29ce484222325`, prime `0x100000001b3`) over the 8 bytes of
  each word in little-endian order, first word first.
- The cases, in order: the empty list, `[0]`, `[2^64 - 1]`, then 16 random lists. A random list draws
  its length `1 + d % 64` from one draw `d`, then one draw per word. The seed is `0x77616c6c` ("wall").
- Case id: the line number (the header is line 1, so the cases are lines 2 to 20).

## `leaf.txt`

One kernel PTE `e` and one memory length `len` per case: what the lane's `kernel_leaf`, `leaf_attr`,
`Walk::allows` and `judge` give (`Wall/Lane.lean`), and Arm's EL0 rights through the leaf
(`Wall/Arm.lean`). Test: `wall_leaf_vectors`.

```text
leaf <class> <len> <e> <access> <kernel_leaf> <leaf_attr|none> <arm> <allows> <judge>
```

- `access` is `read`, `write` or `exec`.
- `kernel_leaf` is `fault`, or `<pa>/<rwxd>`: the page address and the R, W, X and D flags, `-` for
  each flag that is off.
- `leaf_attr` is the shadow leaf descriptor, or `none`.
- `arm` is the EL0 rights Arm gives through that descriptor, as `rwx` with `-` for each right that is
  off (`---` when there is none). The test checks that the right for `access` is there exactly when
  `fill` would map the page: `leaf_attr` gives a leaf and `Walk::allows` passes.
- `allows` is `Walk::allows(kernel_leaf(len, e), access)`, `0` or `1`: kwemu's rule as the lane
  applies it, so a page outside the memory or a V = 0 entry allows nothing. kwemu's own rule is in the
  model and the proofs.
- `judge` is `judge(probe, kernel_leaf(len, e))`, `0` or `1`. The probe is the leaf with every EL0
  right turned on (AP = EL0 read-write, UXN clear), or `e` read as a descriptor when `leaf_attr` gives
  none. The test also checks that `judge` accepts every leaf `leaf_attr` makes.
- Classes. The enumerated cases are every low byte of `e` (V R W X U G A D) for each address class
  and each high-bit class, each access, and the class is `<address>+<high>`.
  - Address classes, by PPN and `len`: `zero` (page 0, `len` 64 KiB), `last` (the last page inside,
    64 KiB), `end` (the page just past the end, 64 KiB), `top32` (the last page below 2^32, `len`
    2^32), `oa48` (page 2^48, `len` 2^48 + 16 KiB, so only `leaf_attr`'s output-address check
    refuses it), `ppn-ones` (every PPN bit set, `len` 2^64 - 16 KiB).
  - High-bit classes, set on top: `none`, `b8-9`, `b63`, `b54-62`, `b54-63`.
  - Then 2,000 random pairs, each with all three accesses. A pair draws `e`, then `d` for
    `len = 16 KiB * (1 + d % 2^18)` (at most 2^32). An odd pair also draws `p` and puts the page at
    `p % (len / 4096)` with V, U and A set (class `random-inside`); an even pair keeps `e` as drawn
    (class `random`). The seed is `0x6c656166` ("leaf").
- Case id: the line number.

## `walk.txt`

A small memory, a root table `pgd` and an address `va` per case: what the lane's `leaf_entry` and
`walk` give, and where kwemu's walk ends (`Wall/Kwemu.lean`). Test: `wall_walk_vectors`.

```text
walk <case> <len> <pgd> <va> <n> <a1> <w1> ... <an> <wn> <leaf_entry> <walk> <kwemu>
```

- The memory is `len` bytes from address 0, zero apart from the `n` 8-aligned words `w1` to `wn` at
  addresses `a1` to `an`, in address order. kwemu reads it with unaligned loads.
- `leaf_entry` is `none`, or `<table>/<e>`: the leaf table and the last-level entry.
- `walk` is written like `kernel_leaf` in `leaf.txt`.
- `kwemu` is `trap` (a load left the memory), `fault`, or the leaf entry it ends on. The test checks
  that an entry the lane finds is where kwemu's walk ends (`l1_walk_agrees` in `Wall/Layer1.lean`).
- Named cases, one per way `leaf_entry` refuses and one leaf it finds, in a 16 KiB memory with tables
  in pages 1 to 3: `found`, `va-high` (a bit above 47), `root-wraps` (`pgd + 8 * index` wraps past
  2^64; kwemu reads address 8), `root-unaligned` (`pgd` 4; kwemu reads the root entry at byte 12),
  `table-outside`, `invalid-above` (V clear above the last level), `leaf-above` (R set above the last
  level), `leaf-table-outside` (the leaf table past the end, so the last load refuses), and the
  address boundaries `va-bit47` (bit 47 set, found), `va-max` (2^48 - 4096, found) and `va-2p48`
  (exactly 2^48, refused). In `root-wraps` and `root-unaligned` kwemu finds the leaf and the lane
  refuses: the lane is stricter there.
- Then 2,000 `random` cases: a memory of 16 to 64 KiB; `va` below 2^47, from 2^47 to 2^48, at or
  above 2^48, or any 64 bits; `pgd` a page inside, a page past the end, or any 64 bits; up to two
  random words; then, along `va`'s walk, one entry per level wherever its address lies inside (tables
  inside or outside, invalid entries, leaves above the last level, random bits). The draws are in
  `WallVectors/Walk.lean`; the seed is `0x77616c6b` ("walk").
- Case id: the line number (the named cases are lines 2 to 12).

## `fence.txt`

The outer fence (`Wall/Fence.lean`): for every CPU count from 1 to 64, what stage 2 maps, the
words the lane stores for TTBR1, and the TTBR0 and TTBR1 values; for every combination of the host
features the two registers depend on, the TCR_EL1 and SCTLR_EL1 values. Tests:
`wall_fence_vectors`, `wall_register_vectors` and `wall_ttbr_vectors` in
`crates/wasmkernel-lane/src/vm.rs`, on arm64 macOS only; `wall_slot_vectors` in `src/wall.rs`
checks `HostLayout`'s slots against the stage-2 lines on every host.

```text
stage2 <cpus> <len> <n> <hash>
stage2-map <cpus> <len> <i> <ipa> <size> <flags>
el1 <cpus> <stub-pages> <n> <hash>
el1-word <cpus> <stub-pages> <i> <ipa> <word>
regs <asid16> <e0pd> <pan> <dze> <tcr> <sctlr>
ttbr <cpus> <ttbr1> <hash>
ttbr0 <cpus> <cpu> <ttbr0>
```

- `stage2`: `stage2_maps(len, &HostLayout::new(cpus))` has `n` maps, and `hash` is FNV-1a 64 (as in
  `selftest.txt`) over each map's IPA, length and flags word (read 1, write 2, exec 4), first map
  first. Each CPU count has three lengths: 16 KiB, 4 GiB, and `16 KiB * (1 + d % 2^18)` from one
  draw `d` per CPU count, drawn in CPU-count order. The seed is `0x66656e63` ("fenc").
- `stage2-map`: map `i` of that list in full, for 1 and 64 CPUs with a 4 GiB memory. `flags` is
  `rwx` with `-` for each right that is off. `wall_slot_vectors` checks maps 1 and up, and the
  `stage2` hashes with the memory map first, against `HostLayout::slots` and each slot's rights as
  stage 2 maps them.
- `el1`: `el1_table_words(&HostLayout::new(cpus), stub_pages)` gives `n` (IPA, word) pairs, and
  `hash` is FNV-1a 64 over each pair's IPA then word. Every CPU count has stub sizes 1 to 4 pages;
  the test checks that the real stub's size is among them.
- `el1-word`: pair `i` of that list in full, for 1 and 64 CPUs and stubs of 1 and 4 pages.
- `regs`: the TCR_EL1 and SCTLR_EL1 entries of the register list (`fixed_registers`, which
  `Vm::registers` sets) for a host whose probe reads these features, `0` or `1` each (`dze` is
  `HostCpu::dze`, from DCZID_EL0); all 16 combinations, `asid16` the most significant. The test
  also checks that the list sets each register once.
- `ttbr`: for each CPU count, the TTBR1_EL1 entry of the register list, and `hash`, FNV-1a 64 over
  the TTBR0 of each CPU, CPU 0 first: `ttbr0(root, cpu)` in vcpu.rs with the root at the CPU's
  pool slot, which the register list must also set as TTBR0_EL1.
- `ttbr0`: one CPU's TTBR0 in full, for every CPU of the layouts of 1 and 64 CPUs.
- Case id: the line number. `--dump` prints the whole list of a `stage2` or `el1` case (TTBR1 words
  with their table level), every CPU's TTBR0 with its base and ASID for a `ttbr` case, and for a
  `regs` case every field `tcrOk` and `sctlrOk` read.
