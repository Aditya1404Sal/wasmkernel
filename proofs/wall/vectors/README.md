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
- `kwemu` is `trap` (a load left the memory; see `Wall/Kwemu.lean` for the 32-bit kernel), `fault`,
  or the leaf entry it ends on. The test checks that an entry the lane finds is where kwemu's walk
  ends (`l1_walk_agrees` in `Wall/Layer1.lean`).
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
features the two registers depend on, the TCR_EL1 and SCTLR_EL1 values; which memory lengths the
lane accepts. Tests: `wall_fence_vectors`, `wall_register_vectors` and `wall_ttbr_vectors` in
`crates/wasmkernel-lane/src/vm.rs`, on arm64 macOS only; `wall_slot_vectors` and
`wall_memory_vectors` in `src/wall.rs`, on every host.

```text
stage2 <cpus> <len> <n> <hash>
stage2-map <cpus> <len> <i> <ipa> <size> <flags>
el1 <cpus> <stub-pages> <n> <hash>
el1-word <cpus> <stub-pages> <i> <ipa> <word>
regs <asid16> <e0pd> <pan> <dze> <tcr> <sctlr>
ttbr <cpus> <ttbr1> <hash>
ttbr0 <cpus> <cpu> <ttbr0>
memory <len> <ok>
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
- `memory`: `ok` is `1` when `memoryOk` holds for `len` (not empty, a whole number of 16 KiB units,
  at most 4 GiB), the memory `l2_stage2_disjoint` assumes. `wall_memory_vectors` checks
  `memory_len` in `layout.rs`, the length part of `check_memory`, against it. The 19 lengths sit
  around each edge: 0, 4, 8 and 12 KiB, 16 and 20 KiB, 32 KiB, 512 MiB, 1 GiB, 4 GiB less 16 KiB,
  less 4 KiB, 4 GiB, 4 GiB plus 4 KiB and plus 16 KiB, 8 GiB, 64 GiB, 2^63, 2^64 less 16 KiB and
  less 4 KiB.
- Case id: the line number. `--dump` prints the whole list of a `stage2` or `el1` case (TTBR1 words
  with their table level), every CPU's TTBR0 with its base and ASID for a `ttbr` case, every
  field `tcrOk` and `sctlrOk` read for a `regs` case, and each part of `memoryOk` for a `memory`
  case.

## `tlbops.txt`

The TLB operations of the shadow (`Wall/Tlb.lean`): `merge` for every pair of small operations,
the data-page words `tlb_words` gives for each, and the operation `left_op` reads back from
data-page words (`Tlb.ofWords`). Test: `wall_tlbop_vectors`.

```text
merge <a> <b> <result>
words <op> <vm_flush> <asid_flush> <tlbi_count> <pages-hash> <left>
left <vm_flush> <asid_flush> <tlbi_count> <result>
```

- The small operations are `none`, `asid`, `vm` and `pages/<n>` for `n` from 0 to 40. Page `i` of
  a left operand (`a`, and the `words` operand) is `0x0000700000000000 + i * 4096`, of a right
  operand (`b`) `0x1000 + i * 4096`, so a merge that drops, sorts or reorders a page changes the
  result.
- `result` is `none`, `asid`, `vm`, or `pages/<n>/<hash>`: a page list of `n` pages, `hash` being
  FNV-1a 64 (as in `selftest.txt`) over its pages in order.
- `words`: the `vm_flush` and `asid_flush` flags (`0` or `1`), `tlbi_count`, FNV-1a 64 over the
  pages written for the stub, and `left`, the operation `left_op` reads back from those words (a
  `result`).
- `left`: `left_op` over raw words, as `orders_left` reads them from the data page: the two flags as
  words (`0`, `1`, `2`, all ones; a flag is set when it is not zero), `tlbi_count` from 0 to 40, and
  as page slots the 32 pages of a left operand. `result` as above: a count above 32 asks for `asid`.
- The merges come first, `a` the outer loop (44 x 44 lines), then the 44 `words` lines, then the
  656 `left` lines (`vm_flush` the outer loop, then `asid_flush`, then the count). There are no
  random cases; the seed is 0.
- Case id: the line number. `--dump` prints the operands' and the result's pages in full.

## `ring.txt`

The ring's state word (`Wall/Ring.lean`): `ring::step` and `ring::contended` (`ring.rs`) for words
that are states and words that are not. Test: `wall_ring_vectors`.

```text
step <word> <actor> <move> <result>
contended <word> <flag>
```

- The words: IDLE (0), POSTED (1), ANSWERED (2), WITHDRAWN (3), 4 and all ones.
- `step`: `ring::step(word, actor, move)`; `actor` is `vcpu` or `kernel`, `move` one of `post`,
  `answer`, `withdraw`, `take`, `reclaim`, `hand`; `result` is the new word or `none`.
- `contended`: `ring::contended(word)`, `1` or `0`.
- For each word in that order its 12 `step` lines (`actor` the outer loop), all 72 first; then a
  `contended` line for each word, in the same order. There are no random cases; the seed is 0.
- Case id: the line number. `--dump` prints the case.

## `traces.txt`

Traces of the shadow pool (`Wall/Shadow.lean`, the exact model of `Shadow` in `shadow.rs`): each
trace sets up a pool and a memory, then runs operations; after each one the file has what it
returns and FNV-1a 64 over every pool word. Test: `wall_trace_vectors`, which replays each trace
against a real `Shadow` (over a 4 KiB-aligned zeroed buffer of the trace's pages, `pool_ipa` from
the trace, and a `GuestView` over the trace's memory).

```text
trace <id> <name> <pages> <pool_ipa> <len> <pgd> <groups> <memseed> <memhash> <hash>
fill <tag> <va> <access> <relevel> <result> <hash>
write <tag> <pa> <word>
clear <tag> <start> <end> <op> <hash>
clearall - <op> <hash>
pending - <op> <hash>
batched - <n> <hash>
```

- A `trace` line starts a trace: `Shadow::new` over `pages` pool pages at `pool_ipa`, the kernel's
  root table at `pgd`, and a memory of `len` bytes. The operation lines up to the next `trace` line
  are its operations, numbered from 1.
- The memory: its first `4 * groups` pages are the zone, the kernel's tables; every other word is
  zero until a `write`. The zone's word at byte address `a` comes from one SplitMix64 output
  `z = next(memseed ^ (a >> 3))` (`zoneWord` in `WallVectors/Traces.lean`, ported in `wall.rs`):
  page `p` holds tables of level `p % 4`; above the last level mostly table entries to a zone page
  of the level below, at it mostly leaves inside the memory with drawn rights; and of each broken
  kind some: tables of the wrong level, leaves above the last level, tables outside the memory or
  into the pool's IPA range, leaves at or past the memory's end or in the pool's IPA range, table
  entries at the last level, V clear, raw bits, zero. `memhash` is FNV-1a 64 over the zone's words;
  the test checks its expansion against it before the first operation.
- `hash` is FNV-1a 64 over every word of the pool, page 0 first, or `-` when it is the same as after
  the previous operation (or the `trace` line). The test computes it after every operation but a
  `write`, which does not touch the shadow.
- `fill`: `Shadow::fill(memory, pgd, va, access)`; `relevel` is `would_relevel(va)` before the
  fill (`1` or `0`, `State.wouldRelevel`); `result` is `mapped/x` or `mapped/-` (the `exec` flag),
  `upgraded/<va>`, `fault/<access>`, or `relevelled` (the pool was re-levelled and nothing was
  mapped).
- `write`: the kernel changes word `pa` of its memory to `word` (8-aligned, inside the memory).
- `clear`: `clear_range(start, end)`. `clearall`: `clear_all()`. `pending`: `take_pending()`.
  `batched`: `take_batched()`, a count. `op` is `none`, `asid`, `vm`, or `pages/` with the pages
  separated by commas.
- Tags say what the generator made an operation for. Fills: `path` (a walk through tables inside
  the memory to a leaf), `near` (sharing a mapped address's tables down to a level), `again` (a
  mapped address again), `outside` (through a table entry at or past the memory's end), `pool`
  (through a table entry into the pool's IPA range), `random`, `plain` (hand-made); a fill that
  drops the tree for room is tagged `drop` and one that re-levels the pool and stops `relevel`, by
  the model. Writes: `setup` (hand-made tables), `unmap`, `dirty`, `rights`, `remap`, `outside`,
  `pool`, `retarget`, `random`. Clears: `page`, `few`, `group`, `all` (every user address),
  `empty` (`end <= start`), `high` (`start` at or above 2^48), `past` (`end` past 2^48), `random`.
- Names: six traces made by hand, one per path of the pool, come first: `drop` (drop for room),
  `relevel`, `upgrade`, `group-exec` (fill_group skipping exec leaves and the other ineligible
  ones), `clear-tree` (a clear of the whole tree: 32 leaves as pages, 33 as `asid`, a range past
  2^48), `clear-empty` (every clear on an empty tree). Their memories have no zone: writes lay out
  their tables. Then 320 `random` traces of 20 to 200 operations: pools of 5 to 64 pages (half of
  them at most 16), at the IPA a layout gives a CPU, inside the memory, or anywhere below 2^48;
  memories of 64 KiB to 4 MiB with 1 to 4 groups; a root table in the zone or past the memory's
  end. The draws are in `WallVectors/Traces.lean`; the seed is `0x74726163` ("trac").
- Besides each value, the test asserts that the traces drop the tree and re-level the pool (at
  least 50 `pending` results `asid` and 50 `vm`, which `take_pending` gives only after a drop or a
  re-level, 50 fills tagged each, and 50 fills with `relevel` 1), change the kernel's tables (at
  least 500 writes), and meet tables outside the memory and in the pool's IPA range, counted from
  the memory each fill reads:
  at least 100 fills whose walk loads its root entry and that `leaf_entry` then refuses because a
  table lies outside the memory (found with `outside_memory`; a root past the memory's end does
  not count), and at least 50 fills whose walk reaches, through a table entry, a table at an
  address in `[pool_ipa, pool_ipa + pages * 4096)`.
- Case id: `<trace>` prints the trace's lines with their operation numbers; `<trace>:<op>` prints
  the model's state after operation `op` (0 for the new shadow): `next`, the flags, the free and
  used lists of each level, every nonzero pool word, and the words written outside the zone.
