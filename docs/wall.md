# The native lane's wall

On arm64 macOS a sandbox can run its programs on the native lane (`Config::cpu_engine`, or
`--cpu-engine auto` or `native` on the command line): the guest's user code runs at EL0 on the real
CPU, in a Hypervisor.framework VM, while the guest's Linux kernel stays in wasm and keeps all
authority. Without the lane, kwemu, the arm64 emulator in the wasm kernel, runs that code. This
page says what the lane guarantees about memory, what of that is proven, what is only tested, and
what is assumed, so you can decide whether to trust it with code you did not write.

"Proven" on this page means a theorem about a Lean 4 model of the lane's code, checked by Lean.
The model is written from the Rust code in `crates/wasmkernel-lane` and from kwemu's page-table
walk; the Rust code is tied to the model by test vectors that `cargo test` replays, not by a proof
of the Rust source.

## The claim

Two walls:

- **Outer wall.** A program on the native lane can only reach the memory of its own sandbox. It can
  never reach the host, the lane's own code and data, or another sandbox. This holds whatever the
  guest kernel writes into its page tables, so it holds also if an attacker controls the whole guest
  kernel.
- **Inner wall.** Inside the sandbox, a program gets exactly the access the sandbox kernel's page
  tables give it, with the same rules as kwemu. When the kernel takes a page away and flushes, the
  program loses the page before it runs again.

The precise form of the inner wall is the "legal TLB" statement: every access that a program makes
at a virtual address succeeds only if, at some earlier time, kwemu's walk of the kernel's tables
allowed that access to that same page, and the kernel did not flush that address (or switch address
space) on that CPU since then. kwemu's own software TLB gives the same guarantee, as read from its
code (unkernel commit d972500, `src/emu/kwemu.zig`), not proven; with it, the lane is never weaker
than kwemu.

The lane runs with top-byte-ignore for user addresses, so the CPU translates a tagged address as its
untagged address, where kwemu refuses it. The inner wall is therefore stated on the untagged address
(bits 55 to 0). A tagged address gets the same page with the same rights as its untagged address,
never more.

How far this is proven today: one translation (layer 1), the fixed fence around the sandbox (layer
2) and taking access away (layer 3: the shadow pool over time, its flushes, what the CPU may cache,
and the legal TLB statement) are proven on a lane of 1 to 64 CPUs that share the TLBs, each CPU in
exit mode or in ring mode (the polled rings) and switching between them where the code does. That
covers every setting of `--lane-rings` (the `lane_rings` option): `off` (`RingMode::Off`), the
default, exit mode only; `auto`, which moves busy CPUs to ring mode; and `on`, which keeps every CPU
in it. In exit mode the host changes a CPU's shadow only while that CPU's vCPU is stopped; in ring
mode also while the CPU's ring vCPU waits at EL1 in the stub after a post or a withdraw. In both
modes the proofs let the CPU walk the pool at any time, also between any two of the host's stores.
The proofs are about a Lean model of the code; the next sections say which part of the walls rests
on what, which parts of the code are tied to the model by tests, and which are read from the code.
What they assume about the CPU and macOS, part of it untested, is listed under "What is assumed".

The words used here: each CPU of the sandbox has a host thread, called the kernel thread, which runs
that CPU's part of the wasm kernel, and a vCPU, the exit vCPU, which runs the user code at EL0 above
the stub, the lane's small EL1 code. In exit mode each event of the user code (a system call, a
fault, an interrupt, the end of a time slice) stops the vCPU; the kernel thread handles it and
enters the vCPU again. In ring mode a second vCPU, the ring vCPU, runs the user code on a host
thread of its own, the ring thread, and the two sides pass the CPU to and fro through the ring word,
in a page they share (the data page). The kernel thread gives the stopped ring vCPU the CPU (a
hand). At an event the ring vCPU's side sets the word (a post) and waits, mostly in the stub at EL1;
the kernel thread handles the event and sets the word (an answer); the ring vCPU's side sees the
answer (a take) and goes on to EL0, mostly with no exit. When the answer takes too long, or when the
kernel thread wants the CPU back, a post not yet answered is taken back (a withdraw), and the ring
vCPU stops (it is parked).

### Known differences from kwemu

- Tagged addresses, as above: the lane translates them as their untagged address; kwemu refuses
  them.
- A root table address that is not 8-aligned: the lane refuses every address, where kwemu reads
  the root entry with an unaligned load. A root entry whose address (root plus 8 times the index)
  wraps past 2^64: the lane refuses that address, where kwemu reads the wrapped address. Linux
  always uses a page-aligned root, where neither can happen.
- A walk that would read outside the memory: the lane refuses the fill. kwemu's wasm load traps
  there, or, at an address of 2^32 or more, may read the memory at that address modulo 2^32: the
  kernel wasmkernel runs is unkernel's lowered build (`kernel/build.sh lower`), which wraps memory
  addresses to 32 bits. Agreement with kwemu is claimed only for reads inside the memory. A leaf
  whose page does not lie wholly inside the memory: the lane refuses it.
- kwemu adds its `phys_base` to every table and page address. The lane maps physical address `pa`
  at the VM's address `pa` and never reads `phys_base`: it assumes 0, which the kernel sets. Nothing
  checks this while a machine runs.

## What is proven

The model and the proofs are in `proofs/wall/` (Lean 4 v4.37.1 with its own library only, no
Mathlib). Every theorem below is in the namespace `Wall`. Each theorem with hypotheses has an
example that applies it to a concrete case where they hold (a real PTE, memory length and CPU count,
or a state a lane reaches), so none is true only because its hypotheses can never hold. The
descriptor constants the layer-1 theorems are stated with are pinned as literal words in
`WallTest/Constants.lean`.

Layer 1, one translation (`shadow.rs`: `leaf_entry`, `kernel_leaf`, `leaf_attr`, `walk`, `judge`):

| Claim | Theorem | File |
|---|---|---|
| Rights. For every 64-bit kernel PTE `e` and memory length: if Arm's EL0 rules let the shadow leaf the lane builds from `e` (`leaf_attr(kernel_leaf(len, e))`) make an access, then `e` is valid and kwemu's rules let `e` make it: a read needs R, U and A; a write needs W, U, A and D; an instruction fetch needs X, U and A; W without R is refused. | `l1_rights` | `Wall/Layer1.lean` |
| Inside. Such a leaf maps the page `e` points at, and that page lies wholly inside the memory. | `l1_inside` | `Wall/Layer1.lean` |
| Below the host. With a memory of at most 4 GiB, that page ends at or below address 2^32, where the host-only region starts. | `l1_below_host` | `Wall/Layer1.lean` |
| Shape. Apart from its output address, AP and UXN, such a leaf is exactly `0x0020_0000_0000_0f03`: a 4 KiB page descriptor with AttrIndx 0, inner shareable, AF, nG and PXN, and no other bit (no contiguous bit, no DBM, no software bit). | `l1_shape` | `Wall/Layer1.lean` |
| Progress. If kwemu allows an access through a valid PTE whose page lies inside a memory of at most 4 GiB, `leaf_attr` gives a leaf, the lane's own test (`Walk::allows`) passes, and Arm's rules allow the access through that leaf. | `l1_progress` | `Wall/Layer1.lean` |
| Walk. For every memory content, root table address and virtual address: an entry the lane's walk finds is the entry kwemu's walk ends on, and none of kwemu's reads on the way leaves the memory; the lane's answer depends only on 8-aligned words inside the memory; the lane refuses every address at or above 2^48; and when the root entry's address is 8-aligned and does not wrap, a read of kwemu's walk leaves the memory, or both find the same entry, or both refuse. (A read that leaves the memory is a trap in the model; the known differences above say what the deployed kernel does there.) | `l1_walk_agrees` | `Wall/Layer1.lean` |
| Check mode. For each access Arm lets EL0 make through a descriptor that check mode's `judge` accepted, the kernel's leaf allows that access, and the descriptor maps the leaf's page. | `l1_judge_sound` | `Wall/Layer1.lean` |

Layer 2, the outer fence (`layout.rs`: `HostLayout`, `memory_len`; `vm.rs`: `check_memory`,
`stage2_maps`, `el1_table_words`, `fixed_registers`, `tcr`, `sctlr`; `vcpu.rs`: `ttbr0`;
`shadow.rs`: `table_desc`):

| Claim | Theorem | File |
|---|---|---|
| The stage-2 map. For 1 to 64 CPUs and every memory length the lane accepts (`memoryOk`: a whole number of 16 KiB units, at most 4 GiB; the lane also refuses a base that is not 16 KiB aligned): every mapping is 16 KiB aligned and not empty, the host-only slots start at or above 2^32 and end at or below 2^36, and no two mappings share a byte. | `l2_stage2_disjoint` | `Wall/Layer2.lean` |
| The stage-2 rights. Stage 2 maps exactly the memory at address 0 (read, write, execute) and the host-only slots, and each slot is the stub (read, execute), the EL1 tables (read), a CPU's data page (read, write) or a CPU's shadow pool (read). So no slot is both writable and executable, and the pages that hold the CPU's translation tables (the EL1 tables and the pools) are read-only. | `l2_stage2_rights` | `Wall/Layer2.lean` |
| TTBR1. For 1 to 64 CPUs and a stub of up to four pages, every word the lane stores for TTBR1 lies, 8-aligned, in the four table pages of the tables slot. Each word of the three upper levels is a table descriptor with APTable = 01, UXNTable = 1 and nothing else in bits 59 to 63, and links a page of the same slot; each word of the last level has AP[1] = 0 and UXN = 1, so Arm's rules give EL0 no right through it. | `l2_ttbr1_no_el0` | `Wall/Layer2.lean` |
| The roots. CPU `c`'s TTBR0 has the first page of its own pool as its base address and ASID `c + 1`; TTBR1 has the first page of the tables slot as its base address. | `l2_ttbr_roots` | `Wall/Layer2.lean` |
| TTBR0's descriptors. Every leaf `leaf_attr` builds for a memory of at most 4 GiB ends at or below the start of every host-only slot, whatever the CPU count. For 1 to 64 CPUs, the table descriptor `table_desc` builds for any page of a CPU's pool (up to 32 MiB) links a page wholly inside that CPU's own pool slot, which stage 2 maps read-only. | `l2_ttbr0_inside` | `Wall/Layer2.lean` |
| Registers. For each of the 16 combinations of the four host features TCR_EL1 and SCTLR_EL1 depend on (`asid16`, `e0pd`, `pan` and `dze` of `HostCpu`; the probe reads more, such as `lse`, `lse2`, `gran4` and `ctr`, which these two registers do not depend on), the values the lane writes have every bit the claims depend on (listed below). | `l2_registers` | `Wall/Layer2.lean` |
| ASIDs. For up to 64 CPUs, CPU `i`'s ASID `i + 1`, which both its vCPUs (the exit vCPU and the ring vCPU) use, is never 0, is below 256 (it fits an 8-bit ASID) and is no other CPU's. | `l2_asids` | `Wall/Layer2.lean` |

The register bits `l2_registers` checks, each with its reason in `Wall/Fence.lean`: in TCR_EL1,
T0SZ = T1SZ = 16, EPD0 = EPD1 = 0, inner shareable write-back walks for both halves, 4 KiB granules
for both, A1 = 0, IPS from 36 to 48 bits, AS set exactly when the CPU has 16-bit ASIDs, TBI0 = 1,
TBI1 = 0, HA = HD = 0, HPD0 = HPD1 = 0 and DS = 0; in SCTLR_EL1, M = 1, C = 1, WXN = 0 and EE = 0.
These are the registers the lane writes. Others it cannot write also bear on AP and UXN; they are
assumed (item 3a below). One write differs from these values: an entry that owes a flush of the
whole VM (a CPU's first, and the first after a re-level) starts with EPD0 = 1 (`Vm::tcr_walks_off`),
and the stub sets EPD0 back to 0 after the flush. This is a second layer: with EPD0 = 1 the CPU
starts no walk at TTBR0's base before that flush. The proofs do not use it, and no numbered item
under "What is assumed" rests on it: the manual does not settle whether EPD0 = 1 also stops a walk
continued from a cached walk entry, so the model lets the CPU walk before the flush as at any other
time.

Layer 3, taking access away (`shadow.rs`: `Shadow` with its fills, clears, drop for room and
re-level, `would_relevel`, `merge`, `tlb_words` and `left_op`; `vcpu.rs`: `Runner`'s flushes,
`set_pgd`, the flush of the VM a new CPU starts with, the fills that wait while such a flush is owed
(`owes_vm`), `prepare_entry`, the orders an answer leaves unrun (`orders_left`), and ring mode's
hand, answer, leave and the fills during a spin; `ring.rs`: the ring word's `step`; the EL1 stub's
TLB orders, as the specification `Stub.entry`, and its post, withdraw and take; what Arm lets the
CPU cache, as `Wall/Hw.lean` models it):

| Claim | Theorem | File |
|---|---|---|
| The pool invariant. Every word of a table in the shadow is zero, or above the last level a table descriptor `table_desc` builds that links a used pool page of the next level, or at the last level a leaf `leaf_attr` builds whose page lies wholly inside the memory; each page past the root has at most one level and keeps it until a re-level, and no page is linked twice. A new shadow has it over any old words in its pool (`Shadow::new` zeroes only the root), and every fill, range clear, clear of everything and taking of the pending operation keeps it. | `inv_new`, `inv_fill`, `inv_clearRange`, `inv_clearAll`, `inv_takePending` | `Wall/PoolInv.lean` |
| What the CPU reads in the pool. Read with Arm's rules at its level, every word of a page with a level is a table descriptor of a pool page with the next level, a page descriptor at the last level that is not global, has no Contiguous bit and lies inside the memory, or invalid: no block and no global leaf. Every index the model reads or writes the pool at lies inside it. | `inv_hw_words`, `pool_access_inside` | `Wall/PoolInv.lean` |
| Walks stay in the pool. A walk of the pool from TTBR0's base, or from any page with a level, reaches only pool pages with the level it expects and ends in no block, no Contiguous and no global leaf. Walks cached before a fill, a re-levelling one too, still read such pages across that fill and any range clears and clears of the whole tree after it: a fill writes no page at or past its new `next`, and both clears keep every level and `next` and write no page at or past it. From a re-level to the end of the flush of the VM it queues, the host writes only zeros into the pool (the two rows on that flush below), so walks from before the re-level read there what they could read before it, or 0. | `walks_in_pool`, `walks_from_root`, `fill_old_walks`, `clears_old_walks`, `fill_old_levels`, `fill_frame`, `inv_clearRange`, `inv_clearAll` | `Wall/PoolWalk.lean`, `Wall/PoolInv.lean` |
| The TLB orders. TLBI VMALLE1IS empties the TLBs; TLBI ASIDE1IS leaves no entry of the ASID but global leaves; TLBI VAE1IS leaves nothing the ASID could use for the address, walk-cache entries included, so EL0 then translates it only by a new walk from the root. | `hw_vmall_empties`, `hw_asid_removes`, `hw_va_removes`, `hw_va_fresh` | `Wall/Hw.lean` |
| The stub. Its TLB orders for the data-page words remove everything the words ask, and for the words `tlb_words` gives an operation, everything the operation asks, whatever its page count. | `stub_entry_covers`, `stub_entry_covers_op` | `Wall/Stub.lean` |
| Flush coverage. Every fill, range clear and clear of everything that removes or changes a leaf, or a table of a walk, returns or leaves pending an operation that covers it: the page, a flush by ASID, or a flush of the VM after a re-level. `merge` and `tlb_words` only widen an operation, and `tlb_words` turns a page list longer than 32 pages into a flush by ASID. | `coverage_fill`, `coverage_clearRange`, `coverage_clearAll`, `merge_widens`, `words_widens` | `Wall/Coverage.lean` |
| Other CPUs. A CPU, on either of its vCPUs, adds to the TLBs, through TTBR0, only entries of its own ASID and no global leaf, whether or not it owes a flush of the VM: every walk entry it could start from links a page of its own pool with the level the walk expects there, also in every pool image its walks may still read; while it owes a flush of the VM, the level is the page's in one earlier shadow state (next row; in the proof, the CPU's shadow just before the flush became owed). So each CPU's view of the lane is a run of the two-vCPU model, in which other CPUs only add entries it can never use, or, while it owes a flush of the VM, entries that flush removes, and remove entries. (Before the first flush of the VM on a lane just opened the TLBs may hold anything and walks may add anything; no EL0 of the lane runs before that flush, and it empties the TLBs of every CPU.) That the real CPU keeps to the model's reads of the pool rests on items 1, 2, 3, 3e and 3i below. | `RSys.own_new`, `Smp.reach_view` | `Wall/RingGood.lean`, `Wall/Smp.lean` |
| Walks while a flush of the VM is owed. On a lane one of whose CPUs has flushed the VM since the lane was opened (`Smp.Flushed`; no EL0 of the lane runs before that), a CPU that owes a flush of the VM may walk through TTBR0 at any time, from its root and below any walk entry it holds. There is one shadow state with the pool invariant (in the proof, the CPU's shadow just before the flush became owed) such that every word of the pool is its word or 0, and every walk entry the CPU could start below links a page with the level the walk expects in it. And every step of a CPU, whether it owes a flush or not, adds only entries of its own ASID and no global leaf. | `l3_owing_walks` | `Wall/Layer3.lean` |
| No stale access. On a lane of 1 to 64 CPUs sharing the TLBs, in either mode, with switches, while EL0 runs on either vCPU of a CPU, every page descriptor the CPU may translate a user address with, from a TLB entry or by a walk from TTBR0's base or from a cached walk entry, is its shadow's current leaf for the address's untagged form; where the shadow has none, the access faults. | `l3_no_stale` | `Wall/Layer3.lean` |
| Remap and reset. A CPU made anew (one CPU at its reset, and every CPU after a remap, which needs every CPU of the lane gone) has no leaf and owes a flush of the VM, over any old pool words, whatever the TLBs still hold and whatever happened on it before. In either mode, with switches: while a CPU owes a flush of the VM its ring vCPU is parked and its exit vCPU stopped, and every step of the lane, a remap too, keeps the flush owed and both stopped and writes only zeros into the CPU's pool, but the CPU's exit entry, whose stub runs the flush, so when EL0 runs the CPU holds only entries filled after the flush. | `l3_remap_reset`, `ring_quiet_owing_vm` | `Wall/Layer3.lean`, `Wall/RingSys.lean` |
| The legal TLB statement. On every CPU of the lane, in either mode, with switches, every access EL0 makes, on either vCPU, at its untagged address, was allowed to the same page by kwemu's walk of the kernel's tables as some earlier fill read them, and since that fill this CPU had no flush of that page, no flush of everything, no switch of address space and no reset. | `l3_legal_tlb` | `Wall/Layer3.lean` |
| The ring word. For every 64-bit word, actor and move, `ring::step` gives a word exactly for the seven moves of `ring.rs`: the vCPU side posts from IDLE, the kernel thread hands a stopped ring vCPU the CPU from IDLE or answers a post, either side withdraws a post, the vCPU side takes an answer, the kernel thread reclaims a withdrawn event. Every other word, the unknown ones included, moves nowhere, and only POSTED is contended. After an answer no withdraw moves the word, and after a withdraw neither an answer nor a take does. | `ring_protocol` | `Wall/Ring.lean` |
| Re-levels wait for the ring vCPU. `would_relevel`, on which `Runner::fill` leaves the ring before a fill, is exactly the choice of a fill the kernel's tables allow to re-level and stop there (a fill they refuse changes nothing); a fill it says does not re-level keeps every page with a level at that level, keeps the re-level flag and does not lower `next`. | `would_relevel_exact`, `fill_keeps_levels` | `Wall/Stores.lean` |
| A re-level writes only zeros. A fill that re-levels the pool is one `would_relevel` is true for. Each store it makes is a 0, every pool word after it is the word from before it or 0, and no address has a leaf after it. | `Shadow.fill_relevels` | `Wall/Stores.lean` |
| Orders left unrun. The words `prepare_entry` writes for an operation, read back as `orders_left` reads them (`left_op`), cover every page the operation covers, remove everything it removes and give the same words again; and the stub, for any data-page words, runs the TLB orders `Stub.entry` gives for what they read back as. So orders an answer leaves unrun and the exit entry merges back are never narrowed. | `words_round_trip` | `Wall/Stores.lean` |
| Walks during a host operation. The host changes the pool by 64-bit stores, and the ring vCPU's walks may read the pool between any two of them; the stores of a fill, a range clear or a clear of everything give its pool. For a fill that would not re-level, a range clear or a clear of everything, at the pool after every prefix of its stores: every walk from the root or from a page that had a level before the operation reads only pool pages with the level it expects and ends in no block, no Contiguous and no global leaf; and, unless a fill drops the tree for room, a walk for an address from the table of the shadow's walk for it ends, if in a leaf, in the shadow's leaf from before or after the operation. | `ring_fill_walks`, `Shadow.stores_apply` | `Wall/Stores.lean` |
| The two vCPUs. In every state the model reaches: the exit vCPU runs only in exit mode with the ring vCPU parked, the ring vCPU is live only in ring mode with the exit vCPU stopped, and the mode changes only with both stopped; both translate with the CPU's one TTBR0; and EL0 starts on either only through a resume that runs the orders published for it (the ring vCPU's take, or the exit vCPU's entry). | `ring_handover` | `Wall/RingSys.lean` |
| Quiet while a flush of the VM is owed. In every state the model reaches, while a CPU owes a flush of the VM (its pending operation, its shadow's re-level flag or the published orders ask for one), its ring vCPU is parked and its exit vCPU stopped, no step writes anything but zeros into its pool, and the only step that lets a vCPU run is the exit entry, which runs TLBI VMALLE1IS before EL0: after it the CPU's TLBs and walk caches hold only what the CPU filled after that flush, whatever it walked before. | `ring_quiet_owing_vm` | `Wall/RingSys.lean` |
| What every state keeps, in either mode. Every state the two-vCPU model reaches keeps one invariant: EL0 runs, on either vCPU, only with nothing owed (no pending operation, no shadow flag, no orders unrun, and the current pool the only image its walks may read); every leaf entry EL0 could use agrees with the shadow or the operation now owed removes it, and is not global unless a flush of the VM is owed; and, unless a flush of the VM is owed, the pool images its walks may read form runs between the host's barriers: every level a run has, the shadow has, and, unless a flush of the ASID is owed, every table of a run's walks is the same table in the shadow's walks; and every walk entry EL0 could use links a page of each run with its level. | `RSys.reach_rgood` | `Wall/RingGood.lean` |

`l3_no_stale`, `l3_owing_walks`, `l3_remap_reset` and `l3_legal_tlb` are proven on a model of the
lane's CPUs over time. Each CPU (`Wall/RingSys.lean`) has the kernel's memory, its shadow, the
operation it owes (`Runner`'s pending operation merged with what the shadow leaves pending and with
the orders its data page holds unrun), the TLBs and walk caches, its mode, its two vCPUs (the exit
vCPU running or stopped; the ring vCPU parked, in the stub at EL1, or at EL0), the ring word, the
pool images its walks may still read, and a history of its fills, flushes, switches, resets and
EL0's accesses. While both vCPUs are stopped, or while the ring vCPU waits in the stub after a post
or a withdraw, the host fills, reading each table word of the kernel's at some moment during the
fill; flushes a range or everything; switches address space; or clears code pages before an entry.
It fills only while no flush of the VM is owed, and, while the ring vCPU is not parked, only with
fills that do not re-level; a fill that re-levels maps nothing, so the page it was for is mapped by
a later fill, after the flush. Each of the host's 64-bit stores leaves a new pool image, and each of
its `dsb ishst` a barrier among them. With both vCPUs stopped the host may also make the CPU anew,
over its pool's old words; its walks may then still read the images they could read before. The
kernel may write its memory at any time.

The CPU may fill its TLBs and walk caches at any time, from any pool image its walks may still read:
while EL0 or the stub runs, while both vCPUs are stopped, and while a flush of the VM is owed. An
exit entry publishes the owed operation; before the stub's `dsb ishst` the CPU may fill from any
such image, and then the stub runs its TLB orders while the CPU may fill before each of them and
after the last, and EL0 runs. Ring mode starts with both vCPUs stopped. The kernel thread hands the
parked ring vCPU the CPU, or answers a post, after it published the owed operation and ran its own
`dsb ishst`; the ring vCPU takes the answer and runs the published orders, with fills between them,
before EL0 runs; EL0 stops with a post; either side withdraws a post; the ring vCPU then parks, and
the kernel thread reclaims the word and goes back to exit mode. In ring mode the kernel thread may
also find, after it published the owed operation, that it flushes the VM: then it runs no entry and
goes back to exit mode, and from there on only the data page owes the flush. The kernel may run and
the host flush before the exit entry merges those orders back and runs them. EL0 accesses memory
through anything the CPU may translate with; an exit stops the exit vCPU. The lane (`Wall/Smp.lean`)
is all its CPUs over one shared cache, one step at a time: a CPU's own step; walks through TTBR1,
which add entries no user address matches, and any entry may leave at any time; or, with every vCPU
of the lane stopped, a remap, which gives the lane another memory and makes every CPU anew over its
pool's old words, with the TLBs and the images its walks may read as they were. A lane just opened
has every CPU just made, in exit mode with its ring vCPU parked, over any old words in its pool, and
with anything in the TLBs.

No harmful entry is cached before a flush. After a re-level, and in a CPU made anew, walk entries
the CPU cached earlier may link pool pages that are given another level later. If such a page held a
new leaf table where the walk expects the table above one, the walk would take leaf words, which the
guest controls, as table descriptors into the memory, and could then cache a global leaf, which
every ASID matches, for any page stage 2 maps. The flush the CPU owes would remove that entry, but
until then EL0 of another CPU could use it. This cannot happen, whatever walks the CPU makes before
that flush, because the pool never holds such a page while the flush is owed. From the moment a CPU
owes a flush of the VM until the stub has run it, both its vCPUs are stopped, or run the stub only
as far as the flush, and the host writes only zeros into its pool: a fill that re-levels stores only
zeros, queues the flush and maps nothing (`Shadow.fill_relevels`); while the flush is owed, no fill
writes anything (`Runner::fill`, read from the code and tested), and clears and `Shadow::new` store
only zeros (`ring_quiet_owing_vm`).

So take the CPU's shadow just before the flush became owed, and call it `s0`: for a re-level, the
shadow before the fill that re-levels; for a CPU made anew, at its reset or after a remap, the
shadow it had before that; for a CPU of a lane just opened, its new, empty shadow. (When a CPU that
owes such a flush already is made anew, the window goes on and `s0` stays; a second re-level cannot
come in a window, since no fill does.) Each pool word is the word `s0` has there, or 0, and each
walk entry the CPU could start below links a page with the level the walk expects there in `s0`. A
walk in that window therefore reads on every page the kind of words its level holds in `s0`, or 0,
and what it caches is of the CPU's own ASID and not global (`l3_owing_walks`); the flush removes it
before the CPU's own EL0 runs. Before the first flush of the VM on a lane just opened, the TLBs may
hold anything, so walks may cache anything; but every CPU then owes its first flush, so no EL0 of
the lane runs, and the first of those flushes empties the TLBs of every CPU (`Smp.Flushed`).

Outside that window, every walk entry a CPU starts from links a page of its own pool with its level,
also when a walk reads the pool in the middle of a host operation: the images between two of the
host's barriers look to a walk like states with the same levels and upper tables; the shadow keeps
those levels, and those upper tables unless a flush of the ASID is owed (`RSys.reach_rgood`); and
after a walk read an image made after a barrier, no walk reads one from before it (item 3i). So from
the lane's first flush of the VM on, a CPU adds only entries of its own ASID and no global leaf
(`RSys.own_new`); no two CPUs share an ASID (`l2_asids`), so no CPU's entries serve another, and
each CPU's view of the lane is a run of the two-vCPU model (`Smp.reach_view`). Every such run keeps
one invariant (`RSys.reach_rgood`), and the theorems follow from it.

The layer-3 model of `Shadow`, `merge`, `tlb_words`, `left_op` and the ring word is tested against
the code: on every replayed trace a real `Shadow` makes the same choices as the model,
`would_relevel` included, and leaves the same words in its pool, and `merge`, `tlb_words`, `left_op`
and `ring::step` give what the model gives (next section). The pool invariant is also checked on the
real pool's words at the start of every trace and after every operation that can change them.
`Runner`'s bookkeeping and the stub are modelled as read from the code (below).

The stub flushes at most 32 pages one by one. `tlb_words` turns a longer page list into a flush by
ASID, and `merge` turns two page lists longer than 32 pages together into a flush by ASID
(`words_widens`, `merge_widens`).

How the walls rest on these:

- The outer wall, against the host and other sandboxes. Stage 2 is the only path from the VM to the
  host's memory, and it maps the sandbox's own memory and the host-only slots, nothing else
  (`l2_stage2_rights`, `l2_stage2_disjoint`). So no code in the VM, at EL0 or EL1, reaches any other
  host memory, another sandbox's included. This rests on the CPU and Hypervisor.framework (items 1
  and 2 below), and on `Vm::open` mapping exactly the list `stage2_maps` gives and `Vm::remap` its
  first entry (read from the code; the list itself is tested).
- The outer wall, against the lane's own slots. EL0 reaches a slot only through stage 1. TTBR1 gives
  EL0 nothing (`l2_ttbr1_no_el0`, `l2_ttbr_roots`; the last step, from those words to "no EL0 access
  to any TTBR1 address", is Arm's hierarchical permissions with HPD1 = 0, an argument in the
  theorem's comment, not a Lean proof; with FEAT_E0PD the lane also sets E0PD1, so the CPU refuses
  EL0's TTBR1 accesses before any walk). TTBR0 is the CPU's shadow root in its own read-only pool
  (`l2_ttbr_roots`, `l2_stage2_rights`); every leaf the lane builds ends at or below 2^32, since
  `check_memory` refuses a memory over 4 GiB (`l1_below_host`, `l2_ttbr0_inside`), and every table
  descriptor it builds links its own pool (`l2_ttbr0_inside`). That every word the CPU reads in the
  pool at its level is one of these, over every sequence of fills, clears, drops and re-levels, is
  layer 3's pool invariant (`inv_fill` and the others, `inv_hw_words`); that every walk the CPU
  makes, from the root or from a cached walk entry, reads only such words is `walks_in_pool` with
  the invariant behind `l3_no_stale`: a cached walk entry links a pool page with the level the walk
  expects there; while a flush of the VM is owed, that is the page's level in one earlier shadow
  state (in the proof, the CPU's shadow just before the flush became owed), and each word is that
  state's word or 0 (`RSys.own_new`, `l3_owing_walks`). For the real CPU this rests on the same
  items as the layer-3 theorems in the next bullet, items 2, 3, 3e and 3i below among them.
- The inner wall, for one translation: the lane never grants more than kwemu (the first part of
  `l1_walk_agrees`, `l1_rights`, `l1_inside`), and grants what kwemu grants up to the known
  differences (`l1_progress`, the last part of `l1_walk_agrees`). Over time: `l3_no_stale` and
  `l3_legal_tlb`, which use layer 1, say that EL0 translates only with the shadow's current leaves
  and that each access was allowed by kwemu's walk with no flush or switch since. For the real CPU
  the layer-3 theorems rest on what layers 1 and 2 rest on (items 1, 3a, 3c, 3d, 4, 5 and 6 below)
  and on items 2, 3, 3b, 3e, 3f and 3i. They also rest on the code being as the lists after the
  items say, in ring mode with the ring word carrying the orders between two cores. Items 2, 3e and
  3i and what the ring word carries are not tested; 3c and 3d, the Lean readings of Arm's manual and
  of kwemu, rest on review; 3b and 3f are read from the code; item 3, the stub, is tested only in
  part. The inner wall also needs the kernel's flushes (item 7).

Choices in the model:

- `Arm.el0Page` gives a descriptor the most rights any setting of TCR_EL1.HA and HD allows (it
  ignores AF, and DBM makes a readable page writable), so every theorem that bounds what the CPU
  grants holds also for the lane's real settings (HA = HD = 0). `l1_progress` is the other way
  round, a lower bound on what the CPU grants; it holds for the real settings because every leaf
  the lane builds has AF = 1 and no DBM (`l1_shape`).
- The replayed traces start from an all-zero pool. The proofs start a CPU from any old words in its
  pool (`inv_new`, `RSys.State.fresh`): `Shadow::new` zeroes only the root, and after a CPU reset or
  a remap the old pages keep their words. On a lane just opened the proofs let walks read those old
  words too, but the root only as `Shadow::new` leaves it: the code's pools are then pages of zeros,
  so the root was zeros before.
- The lane's CPUs take steps one at a time. A CPU's entry, with its stub's TLB orders and the fills
  between them, is one step, and so is each of the host's operations, in either mode, with every
  pool image it leaves kept for this CPU's later walks: a walk of this CPU in the middle of a host
  operation is, in the model, a walk after it that reads the image from the middle. Steps of other
  CPUs that a real run makes during one only add entries of their own ASIDs, which this CPU cannot
  use, or remove entries, so they could come before or after it. (Before the first flush of the VM
  on a lane just opened they may add anything, but a CPU's entry then runs a flush of the VM, which
  removes what came before it, and after that flush the TLBs start empty for every CPU.) This CPU's
  own ring vCPU may withdraw its post and stop during a host operation; those moves read neither the
  pool nor the orders, so they too could come before or after it. This is an argument, not proven:
  the model has no finer interleaving.
- A CPU's walks may read any pool image since its stub's last `dsb ishst` (in ring mode, since the
  kernel thread's `dsb ishst` before its last answer or hand), back to the last of the host's
  barriers a walk has read past, each word as one of the host's stores left it. The model needs no
  order in which the walker sees the host's stores beyond what the barriers give.
- The stub's local `tlbi aside1` after a hand-over between a CPU's two vCPUs (`stub.rs:239-247`) is
  left out. It removes only entries of the CPU's own ASID; correctness rests on the inner
  shareable orders, and leaving it out only lets the cache hold more.
- The EL1 half's entries come from TTBR1, which gives EL0 nothing; the model lets them appear at any
  time as entries no user address matches. With T0SZ = T1SZ = 16, TBI0 = 1 and TBI1 = 0
  (`l2_registers`), the CPU translates through TTBR1 only an address whose bits 63 to 48 are all
  ones, and gives a Translation fault for any other address whose bits 55 to 48 are not zero;
  through TTBR1 EL0 has no right (`l2_ttbr1_no_el0`).
- A fill reads each table word of the kernel's at some moment during the fill, maybe a different
  moment for each word; the kernel may write its memory between them.
- Two test knobs of the shadow, which exist only in test builds (`cfg(test)` or the `test-hooks`
  feature), are not in the model: `widen_next` widens one fill on purpose, and `keep` makes range
  clears leave one page's leaf in place. The proofs cover builds without them.
- The ring thread's fatal path (`post_fatal`, `ring.rs:488-496`) is not in the model. When the ring
  vCPU stops in a way the code does not expect, its thread posts that as the event and parks, and
  the kernel thread ends the machine when it reads it. If an event was posted already and the kernel
  thread withdraws it first, the CPU goes on in exit mode, as after any withdraw.
- `outside_memory`, with which the lane counts and logs a refused walk that met a table or a page
  outside the memory, is a diagnostic. It is outside the model and outside the claim.
- `judge` serves check mode (`--lane-check`), a diagnostic; `l1_judge_sound` says what an accepted
  descriptor gives.

## What is tested

The model writes case files into `proofs/wall/vectors/` (`lake exe wall-vectors`); they are
committed, and Rust tests named `wall_` read them with `include_str!` and replay each case against
the real functions, so `cargo test` needs no Lean. `lake exe wall-vectors --check` regenerates the
files in memory and fails if they differ from the committed ones. The `wall_` tests run in the
default `cargo test`; none is ignored or gated by an environment variable or a feature. The tests in
`src/wall.rs` have no platform gate: they run wherever the crate's tests run. The tests in
`src/vm.rs` and `src/vcpu.rs` run on arm64 macOS only, like the rest of those modules, through the
cargo runner `scripts/macos-sign-run.sh`. File formats and case ids are in
`proofs/wall/vectors/README.md`.

| Vector file | Rust test | What it checks against the code | Hosts |
|---|---|---|---|
| `selftest.txt` | `wall_selftest_fnv` (`src/wall.rs`) | The reader and the FNV-1a 64 hash the other files use, against the model's: 19 cases. | every host |
| `leaf.txt` | `wall_leaf_vectors` (`src/wall.rs`) | `kernel_leaf`, `leaf_attr`, `Walk::allows` and `judge` on 29,040 cases: every value of the PTE's eight low bits for each of six address classes (the memory's first page, its last page, the page past its end, the last page below 2^32, the page at 2^48, every PPN bit set) and five high-bit classes, with each access; and 2,000 random PTE and length pairs with each access. Also that Arm's right for the access is there exactly when `fill` would map the page. | every host |
| `walk.txt` | `wall_walk_vectors` (`src/wall.rs`) | `leaf_entry` and `walk` on 11 named cases (each way the walk refuses, a leaf found, the boundaries at 2^47 and 2^48, the wrapping and the unaligned root) and 2,000 random memories; and that an entry the lane finds is where kwemu's walk ends. | every host |
| `fence.txt` | `wall_slot_vectors` (`src/wall.rs`) | `HostLayout`'s slots and their rights, for every CPU count from 1 to 64. | every host |
| `fence.txt` | `wall_memory_vectors` (`src/wall.rs`) | `memory_len`, the length part of `check_memory`, against `memoryOk`, the memory `l2_stage2_disjoint` assumes: 19 lengths around each edge (0, lengths that are not whole 16 KiB units, 4 GiB less and more 4 KiB and 16 KiB, up to 2^64 less 4 KiB). | every host |
| `fence.txt` | `wall_fence_vectors` (`src/vm.rs`) | `stage2_maps` for every CPU count from 1 to 64 and three memory lengths, and `el1_table_words` for every CPU count and stubs of 1 to 4 pages (the real stub's size among them). | arm64 macOS |
| `fence.txt` | `wall_register_vectors` (`src/vm.rs`) | The TCR_EL1 and SCTLR_EL1 values in the register list a vCPU gets (`fixed_registers`) for all 16 feature combinations, each register set once. | arm64 macOS |
| `fence.txt` | `wall_ttbr_vectors` (`src/vm.rs`) | `ttbr0` for every CPU of every layout, and the TTBR0_EL1 and TTBR1_EL1 entries of the register list. | arm64 macOS |
| `tlbops.txt` | `wall_tlbop_vectors` (`src/wall.rs`) | `merge` for every pair of 44 small operations (none, a flush by ASID, a flush of the VM, page lists of 0 to 40 pages) and the data-page words `tlb_words` gives the stub for each, with the operation `left_op` reads back from them; and `left_op` on 656 raw data-page words (each flag word 0, 1, 2 or all ones, counts from 0 to 40), as `orders_left` reads the orders an answer left unrun. | every host |
| `ring.txt` | `wall_ring_vectors` (`src/wall.rs`) | `ring::step` for every actor and move from each of the four states and two unknown words (72 cases), and `ring::contended` for each word (6). | every host |
| `traces.txt` | `wall_trace_vectors` (`src/wall.rs`) | A real `Shadow` against the exact model: 326 traces (6 made by hand, one per path of the pool, and 320 random) of operations (`fill`, writes to the kernel's tables, `clear_range`, `clear_all`, `take_pending`, `take_batched`; 37,126 at the time of writing), comparing what each call returns, for each fill also `would_relevel` before it, and, after each call, a hash of every word of the pool; and the pool invariant on the words reachable from the root, at the start of each trace and after each operation but a write to the kernel's tables. | every host |

One more `wall_` test checks, with no vector file, what layer 3 assumes of a remap:
`wall_remap_needs_every_cpu_gone` (`src/vcpu.rs`, arm64 macOS). It remaps the lane
while a CPU of it exists and checks that the lane breaks, for that CPU and for a CPU made after;
and on a new lane, that a CPU made after a remap, with no CPU left, enters with `vm_flush` = 1 in
its data page, the flush of the VM that `l3_remap_reset` starts from.

Five of the lane's tests on the real CPU (arm64 macOS) check gates the model takes from the code as
conditions of its steps. Three are about the flush of the VM:
`a_fill_while_a_vm_flush_is_owed_writes_nothing` (`src/vcpu.rs`), that `Runner::fill` leaves the
first four pages of the pool as they are and asks for a retry while the flush is pending or while
the data page still holds it unrun, and maps the page once it is not owed;
`an_exit_mode_re_level_maps_only_after_the_vm_flush` (`tests/engine.rs`), that with rings `off` no
fill maps a page between a re-level and its flush, one entry runs the flush, and EL0's load then
reads its page; and `a_re_level_under_rings_waits_for_the_ring_vcpu_to_stop` (`tests/engine.rs`),
that under rings `on` the ring vCPU stops before a re-level, no fill maps before the flush, and the
entry after it goes by exit. The other two, in `tests/engine.rs` too:
`an_entry_owing_a_vm_flush_starts_with_ttbr0_walks_off`, that a new CPU's first entry, which owes
the VM's flush, goes by exit under rings `off` and `on`, and that later entries owe none; and
`the_two_vcpus_flush_their_asid_on_switch`, that with the mode flipping every slice the guest never
reads through a mapping removed while the other vCPU was active. The tests that count entries owing
the flush also check the second layer, that each of them starts with TCR_EL1.EPD0 = 1.

The trace test also asserts that the traces reach the paths that matter, counting from what the code
returns and from the memory each fill reads: at least 50 `take_pending` results of each of a flush
by ASID (which only a drop for room leaves) and a flush of the VM (which only a re-level leaves),
and 50 fills the model marks as each; at least 50 fills before which `would_relevel` says yes; at
least 500 writes to the kernel's tables between operations; at least 100 fills whose walk loads its
root entry and then meets a table outside the memory; at least 50 fills whose walk meets a table at
an address in the pool's range of VM addresses; and that the pool invariant was checked on at least
30,000 pool states, at least 15,000 of them with a leaf. At the time of writing: 508 and 122
`take_pending` results, 804 and 125 marked fills, 317 fills with a yes of `would_relevel` (the
kernel's tables refuse the other 192), 5,271 writes, 4,828 fills meeting a table outside the memory,
3,504 meeting a table in the pool's range, and 32,181 pool states checked, 21,589 of them with a
leaf.

## What is assumed

The proofs and the tests rest on these:

1. The CPU follows the Arm Architecture Reference Manual (DDI 0487; the section numbers on this page
   are those of issue N.a) for EL0 permissions, table walks, the TLB and walk caches, the memory
   order of load-acquire and store-release, and TLBI (including: an invalid entry is never cached;
   TLBI by ASID and TLBI by VA without "last level" also remove walk-cache entries for that ASID or
   address; IS variants reach every core of the inner shareable domain that Hypervisor.framework
   runs vCPUs on).
2. Hypervisor.framework applies stage 2 as mapped and keeps the VM's TLB state correct when it moves
   a vCPU between cores. It runs the VM's EL1&0 translation regime with stage 1 as the lane's
   SCTLR_EL1 and TCR_EL1 set it: HCR_EL2.DC = 0 (with DC = 1, stage 1 acts as off, so EL0 addresses
   would be VM addresses and reach every slot stage 2 maps), HCR_EL2.TGE = 0 (with TGE = 1, EL0's
   accesses would no longer go through the stage 1 the lane sets), and no EL2 control changes what
   AP and UXN mean. The lane neither writes nor checks HCR_EL2. While a vCPU is stopped (the exit
   vCPU between its runs; the ring vCPU while parked, and while its thread handles an exit), the CPU
   may still walk the VM's EL1&0 translation regime: the proofs let it walk at any time
   (`Own.hwFill`), so they do not rest on Arm's rules for walks out of context (D8.1.5, R_NRJPP,
   R_FKCKH), which speak of EL2 and EL3 only. What is assumed is that such a walk, like any other,
   uses the registers the lane set and stage 2 as mapped, and that what it caches is tagged with the
   VM's VMID, so the stub's TLBIs remove it. Not tested.

   The host makes its pool stores visible to the CPU's walks with three `dsb ishst`: in
   `Runner::answer` before an answer or a hand (`vcpu.rs:713-718`), before `hv_vcpu_run`
   (`vcpu.rs:1024-1029`), and in `Shadow::alloc` between a new table page's zeros and the store that
   links it (`shadow.rs:789-794`). Each makes the stores before it visible to walks on other cores
   only if it runs on the core that made them. If macOS moves the thread between its stores and
   its DSB, this rests on XNU's context switch running a DSB on the old core (read from XNU's
   source, not documented). The DSB before `hv_vcpu_run` covers only a move after it. The EL1 tables
   are not among these stores: the thread that opens the lane stores each of their words once, over
   zero, before the VM exists, so a walk reads a word whole or finds no entry and faults. Not
   tested.
3. The EL1 stub does what its specification in the model says: before EL0 runs, after every exit and
   after every answer the ring vCPU takes (in ring mode EL0 mostly resumes that way, with no exit),
   it runs the queued TLB operation, then `dsb ish` (its WFI and WFE path returns to EL0 without an
   exit or a post, and the host has queued nothing since); it touches no TTBR0 address before that
   is done; it only ever returns to EL0t (never to EL1 with a guest-chosen state); it never writes
   EL0 addresses; it is the only EL1 code.

   3a. System registers the lane does not write keep values that leave AP and UXN with the meaning
   the model gives them (no permission indirection, no permission overlays). The lane writes
   TCR_EL1 and SCTLR_EL1 itself (layer 2). The EL1 registers left are the ones Hypervisor.framework
   gives it no access to, named here: TCR2_EL1, PIR_EL1, PIRE0_EL1, POR_EL1, POR_EL0 and
   SCTLR2_EL1. A probe on one Mac (macOS 26.6.2) found: `hv_vcpu_get_sys_reg` and
   `hv_vcpu_set_sys_reg` return `HV_BAD_ARGUMENT` for each; the VM reads ID_AA64MMFR3_EL1 as 0; and
   an MRS or MSR of any of them at EL1 takes an exception with EC 0x0 (unknown reason). So nothing
   in the VM can set them. The assumption is that they have no effect on the VM's EL1&0 regime:
   effective TCR2_EL1 = 0, so neither permission indirection (PIR_EL1, PIRE0_EL1) nor permission
   overlays (POR_EL1, POR_EL0) apply. One argument would narrow this: with HCRX_EL2.TCR2En = 0, EL1
   accesses to TCR2_EL1 trap to EL2 and the effective value of its fields is 0, which the exceptions
   and ID_AA64MMFR3_EL1 = 0 fit. It is not confirmed against the manual, so the plain assumption
   stands.

   3b. Only the host, on the CPU's own thread (its `Runner`), writes a CPU's shadow pool: in exit
   mode only while that CPU's vCPU is stopped; in ring mode also while the ring vCPU waits at EL1
   in the stub after a post or a withdraw, never while EL0 runs on either vCPU (read from the code:
   `answer()` returns only on a post or a withdraw, `vcpu.rs:739-752`).

   3c. The Lean text of Arm's rules (EL0 permissions, walks, TLB, walk caches, TLBI) is a faithful
   reading of the Arm Architecture Reference Manual. Nothing tests it; it rests on review against
   the manual's sections, which the Lean files cite by title. Where the manual does not settle a
   rule the model needs, the rule is an item of its own (3i).

   3d. The Lean text of kwemu's `translate` (unkernel commit d972500, `src/emu/kwemu.zig`) is a
   faithful reading of it. kwemu is not in this repository, so no test checks this; it rests on
   review against that source. A functional cross-check: the lane's machine tests run kwtest, the
   guest test program that passes on kwemu, on the lane.

   3e. With two TLB entries (walk entries included) for one address, the CPU translates with one of
   them or raises a TLB conflict abort; it does not combine them. The lane writes a new leaf with no
   TLBI since the old one, that is, without break-before-make: an upgrade writes it over the old
   leaf, and a flush of a page and its refill before the next resume, as at a copy-on-write fault,
   clears the old leaf and writes the new one, to another page. After a drop for room the same holds
   for walk entries. The lane does this while the vCPU is stopped or, in ring mode, while the ring
   vCPU waits at EL1 in the stub, and the CPU may walk all the while, so until the stub's flush the
   TLB may hold the old entry and the new one. The stub touches no TTBR0 address there, and it runs
   the queued flush before EL0 runs (item 3); `l3_no_stale` shows that every entry EL0 can use gives
   the shadow's current leaf, so the entries EL0 can meet agree. Not tested.

   3f. Hypervisor.framework's own returns to EL0 without the stub (after a kick, a cancelled run or
   a virtual timer), and the ring thread's re-runs of the ring vCPU (`ring.rs:442`,
   `vcpu.rs:1008-1073`), change nothing EL0 can use: the host changes no shadow word and no
   data-page word on them (read from the code), so nothing is queued that the stub has not run. A
   re-run returns to where the vCPU was, to EL0 only if it was at EL0, and nothing changes while EL0
   runs.

   (Items 3g and 3h of earlier versions of this page, both about the time between a re-level and its
   flush, are gone: the proofs no longer need them. The other items keep their letters.)

   3i. How the host's stores reach the CPU's walks. A walk reads each pool word with one single-copy
   atomic 64-bit read, and the host's stores are aligned 64-bit stores, so a walk sees each word
   whole, old or new: that is Arm's (B2.2.1). A store to the tables is visible to walks after a DSB
   on the core that made it (D8.2.6, R_SPVBD; assumption 2 for the core). The one premise left: a
   walk reads the linked table only after reading the descriptor that links it, and reads it from
   memory, not from a copy kept by physical address (Arm allows such copies when
   ID_AA64MMFR1_EL1.nTLBPA = 0). With it, a walk that read a word the host stored after one of its
   `dsb ishst` sees every store the host made before that DSB (the model's floor, `SeenFill`); the
   manual leaves the order of a walk's reads at different levels open (B2.3). Not tested. All the
   layer-3 theorems (those named `l3_`) rest on it, in both modes, and through `RSys.own_new` so
   does the outer wall against the lane's own slots.
4. The host Rust code outside the modelled functions is memory-safe and checks every guest address
   through `GuestView` (tested by the existing suites, not proven).
5. wasmtime isolates the guest kernel's wasm, as it does without the lane.
6. Lean's kernel is sound. Proofs by `bv_decide` and `native_decide` also trust Lean's compiler
   (see the axioms below).
7. For the inner wall only: the guest kernel flushes after it removes or narrows a mapping, as Linux
   does on real hardware.

Also read from the code, and not proven; tested only where an item says so:

- `Vm::open` maps exactly the list `stage2_maps` gives, and `Vm::remap` maps its first entry, the
  memory, in place of the old one (the list itself is tested).
- `check_memory` refuses a memory whose base is not 16 KiB aligned. (Its length part is
  `memory_len`, tested against `memoryOk`.)
- `write_el1_tables` stores the words `el1_table_words` gives for the real stub's page count (the
  words are tested for that page count among others).
- `prepare_entry` writes the words `tlb_words` returns into the CPU's data page (`tlb_words` itself
  is tested).
- `Runner::fill` writes nothing while the CPU owes a flush of the VM: its pending operation, its
  shadow's re-level flag or the data page's `vm_flush` word asks for one (`Runner::owes_vm`,
  `vcpu.rs:517-536`). It is the only caller of `Shadow::fill`, and the other writers of the pool,
  the clears and `Shadow::new`, store only zeros. The model has it as a premise of `Own.fill`.
  Tested: `a_fill_while_a_vm_flush_is_owed_writes_nothing` and
  `an_exit_mode_re_level_maps_only_after_the_vm_flush` (above); that a fill that re-levels maps
  nothing is tied to the model by the trace vectors.
- The second layer, which the proofs do not use: an entry that owes a flush of the VM starts with
  TCR_EL1.EPD0 = 1 (`Runner::enter`, `Vm::tcr_walks_off`), and the stub runs TLBI VMALLE1IS, DSB
  ISH, then clears EPD0 and runs ISB, with only loads and stores through SP (its data page, through
  TTBR1) and no DC or IC by address before. In the model such an entry is like any other
  (`Own.enter`, `StubRun`). Checked by the lane's tests:
  `the_stub_turns_ttbr0_walks_on_only_after_the_vm_flush` (`src/stub.rs`) reads the stub's code;
  `an_entry_owing_a_vm_flush_starts_with_ttbr0_walks_off` (`tests/engine.rs`) reads TCR_EL1 through
  `test_tcr` and counts entries through `test_vm_flush_probe`.
- `Runner`'s TLB bookkeeping, as the system model (`RSys.Own`) has it: `Runner::new` starts with a
  pending flush of the VM; `flush` and `set_pgd` merge what `clear_range` and `clear_all` return
  into the pending operation; `fill` merges an upgrade's page; `prepare_entry` runs its code-page
  range clears, then gives the stub the pending operation merged with what `take_pending` returns
  and with the orders an answer left unrun (`orders_left`; its decision, `left_op`, is tied by the
  vectors). Only the first, for a CPU made after a remap, is checked, by the remap test above.
- Each CPU's shadow is made over that CPU's own pool slot (`Runner::new`), and the vCPU's TTBR0 is
  built from that shadow's root. (That a new `Shadow`'s root is its pool's first page is asserted
  for every trace.)
- The host-only region starts as zeroed memory (one anonymous mapping), so every table entry the
  lane has not written is zero, and the pools of a lane just opened are zeros.
- kwemu's `phys_base` is 0 (see the known differences).

In ring mode, also read from the code, each with its test or none:

- An entry that owes the flush of the VM leaves ring mode (`vcpu.rs:364-370`) and runs by exit. The
  flush is in the data page when it leaves, and the exit entry merges it back (`orders_left`); the
  model has this as `Own.publishVm`. Every new CPU's first entry under rings `on` takes this path.
  Tested: `an_entry_owing_a_vm_flush_starts_with_ttbr0_walks_off`.
- A fill that would re-level stops the ring vCPU first (`vcpu.rs:537-541`). Tested:
  `a_re_level_under_rings_waits_for_the_ring_vcpu_to_stop`; `would_relevel` itself is tied to the
  model by the trace vectors.
- The kernel thread changes the pool and the data page only after a post or a withdraw, or with
  the ring vCPU parked (`Runner::answer`, `vcpu.rs:712-753`). Not checked at run time.
- A hand goes only to a parked ring vCPU, from the word IDLE (`vcpu.rs:724-728`). Not checked at run
  time.
- At most one of a CPU's two vCPUs runs: `start_ring` starts from a stopped exit vCPU and the word
  IDLE, `stop_ring` waits for the ring vCPU to park (`vcpu.rs:818-884`). Not checked at run time.
- Both vCPUs come from `make_vcpu` (`vcpu.rs:604`, `ring.rs:374`) with the register list
  `fixed_registers`, which is tested, on the CPU's one data page. Both get their TTBR0 from `ttbr0`,
  which is tested, with the CPU's one pool and index (`vcpu.rs:596`, and `vcpu.rs:827` in
  `start_ring`). That each call passes these is not checked at run time.
- The stub's post, spin, withdraw and take (`stub.rs:164-202`) move the word only as `ring::step`
  says. The word's rule is tested (`ring.txt`); the assembly is in the trusted base (item 3).
- A take goes on at `Lwk_resume` (`stub.rs:199`), so the stub runs the orders the answer published
  before EL0 runs, as after an exit. When the ring thread takes the answer instead, the ring vCPU
  resumes after the stub's exit or at its first entry, which both go on there too
  (`stub.rs:200-208`). Not checked at run time; what the stub runs there is item 3.
- The ring word carries the orders between two cores. The kernel thread writes the order words in
  the data page (`vcpu.rs:662-667`) before it moves the ring word with release order
  (`ring.rs:160-171`). The ring vCPU's side reads the moved word with acquire order before the stub
  reads the order words: the stub with LDAR or LDAXR (`stub.rs:177`, `stub.rs:186`), the ring thread
  with an acquire load (`ring.rs:471-479`); after a hand it is woken through a mutex the kernel
  thread locks after the move (`ring.rs:284-290`, `ring.rs:393-411`). The other way round, the stub
  clears the order words (`stub.rs:249-251`) before a post or a withdraw moves the ring word with
  release order (the stub's STLR and STLXR, `stub.rs:173` and `stub.rs:190`, or the ring thread),
  and the kernel thread reads them only after an acquire load of the moved word (`vcpu.rs:723`,
  `vcpu.rs:741`). Arm's acquire loads and store-release give this order (B2.6.10, Load-Acquire,
  Load-AcquirePC, and Store-Release). Without it the stub could take an answer, read older order
  words, and let EL0 run without the queued flush. The model has each side as one step: `hand` and
  `answer` publish the orders and move the word, and `takeResume` takes the word, runs those orders
  and clears them. Not tested.

## What is not claimed

- No proof of the Rust source itself. The proofs are about the Lean model; the Rust code is tied to
  the model by the replayed vectors.
- No proof of the EL1 stub's assembly, of Hypervisor.framework, of the CPU, or of wasmtime. They are
  in the trusted base above.
- No side channels (caches, timing, speculation). The claim is about architectural access only.
- No availability claim: a program can use all of its CPU time; time slices and the watchdog
  handle that.
- No instruction-cache coherence. It is correctness inside one sandbox, tested by the lane's suites,
  not proven here.
- No proof that the guest kernel itself is correct. The outer wall does not need it; the inner wall
  is stated relative to the kernel's tables and flushes, as on real hardware.

## The axioms

Lean's `#print axioms` lists every axiom a theorem rests on. For the theorems above it lists only:

- `propext`, `Classical.choice` and `Quot.sound`, Lean's standard axioms;
- axioms named `<declaration>._native.bv_decide.ax_<n>` or
  `<declaration>._native.native_decide.ax_<n>`. Lean v4.37.1 adds one for each check that
  `bv_decide` or `native_decide` runs as compiled code; each says that the compiled check returned
  true. Trusting them means trusting Lean's compiler and runtime, the trust that
  `Lean.ofReduceBool` stands for (item 6 above).

No theorem depends on `sorryAx`, and the Lean files declare no axiom. `WallTest/Axioms.lean` pins
each theorem's list with `#guard_msgs`, so `lake build` fails if one changes. The lists, each name
starting with `Wall.`:

| Theorem | Axioms besides `propext`, `Classical.choice` and `Quot.sound` |
|---|---|
| `l1_rights` | `l1_rights._native.bv_decide.ax_1_42`, `ax_1_47` and `ax_1_52` of the same |
| `l1_inside` | `l1_inside._native.bv_decide.ax_1_42` |
| `l1_below_host` | `l1_below_host._native.bv_decide.ax_1_5`, `l1_inside._native.bv_decide.ax_1_42` |
| `l1_shape` | `l1_shape._native.bv_decide.ax_1_42` |
| `l1_progress` | `l1_progress._native.bv_decide.ax_1_<n>` for `n` = 42, 47, 52, 58, 63, 68, 73, 78, 83, 88, 93, 98 |
| `l1_judge_sound` | `l1_judge_sound._native.bv_decide.ax_1_<n>` for `n` = 42, 47, 52, 57, 62, 67, 72, 77, 82 |
| `l1_walk_agrees` | `entry_addr._native.bv_decide.ax_1_10` and `ax_1_5`, `index_le._native.bv_decide.ax_1_5`, `kernelLeaf_of_kwEnd._native.bv_decide.ax_1_41`, `pte_table._native.bv_decide.ax_1_40` and `ax_1_45` (helpers in `Wall/Layer1.lean`) |
| `l2_stage2_disjoint` | `slots_checked._native.native_decide.ax_1_1` (a helper in `Wall/Layer2.lean`) |
| `l2_stage2_rights` | none, and not `Classical.choice` either |
| `l2_ttbr1_no_el0` | `el1_checked._native.native_decide.ax_1_1` (a helper in `Wall/Layer2.lean`) |
| `l2_ttbr_roots` | `l2_ttbr_roots._native.bv_decide.ax_1_16` |
| `l2_ttbr0_inside` | `l1_below_host._native.bv_decide.ax_1_5`, `l1_inside._native.bv_decide.ax_1_42`, `table_desc_oa._native.bv_decide.ax_1_11` and `ax_1_5` (a helper in `Wall/Layer2.lean`) |
| `l2_registers` | none |
| `l2_asids` | `l2_ttbr_roots._native.bv_decide.ax_1_16` |
| `hw_vmall_empties` | none |
| `hw_asid_removes` | none |
| `hw_va_removes` | none |
| `hw_va_fresh` | none |
| `stub_entry_covers` | none |
| `stub_entry_covers_op` | none |
| `inv_new` | `Shadow.desc_bits._native.bv_decide.ax_1_<n>` for `n` = 12, 17, 22; `Shadow.desc_low._native.bv_decide.ax_1_6` |
| `inv_fill` | `l1_shape._native.bv_decide.ax_1_42`; `Shadow.desc_bits._native.bv_decide.ax_1_<n>` for `n` = 12, 17, 22; `Shadow.desc_low._native.bv_decide.ax_1_6`; `Shadow.leaf_shape._native.bv_decide.ax_1_7`; `Shadow.page_eq_of_index._native.bv_decide.ax_1_7` |
| `inv_clearRange` | `Shadow.desc_bits._native.bv_decide.ax_1_<n>` for `n` = 12, 17, 22; `Shadow.desc_low._native.bv_decide.ax_1_6`; `Shadow.page_base._native.bv_decide.ax_1_5` |
| `inv_clearAll` | `Shadow.desc_bits._native.bv_decide.ax_1_<n>` for `n` = 12, 17, 22; `Shadow.desc_low._native.bv_decide.ax_1_6` |
| `inv_takePending` | `Shadow.desc_bits._native.bv_decide.ax_1_<n>` for `n` = 12, 17, 22; `Shadow.desc_low._native.bv_decide.ax_1_6` |
| `fill_frame` | `l1_shape._native.bv_decide.ax_1_42`; `Shadow.desc_bits._native.bv_decide.ax_1_<n>` for `n` = 12, 17, 22; `Shadow.desc_low._native.bv_decide.ax_1_6`; `Shadow.leaf_shape._native.bv_decide.ax_1_7`; `Shadow.page_eq_of_index._native.bv_decide.ax_1_7` |
| `inv_hw_words` | `l1_inside._native.bv_decide.ax_1_42`; `l1_shape._native.bv_decide.ax_1_42`; `Shadow.desc_bits._native.bv_decide.ax_1_<n>` for `n` = 12, 17, 22; `Shadow.desc_low._native.bv_decide.ax_1_6`; `Shadow.leaf_shape._native.bv_decide.ax_1_7` |
| `fill_old_levels` | `l1_inside._native.bv_decide.ax_1_42`; `l1_shape._native.bv_decide.ax_1_42`; `Shadow.desc_bits._native.bv_decide.ax_1_<n>` for `n` = 12, 17, 22; `Shadow.desc_low._native.bv_decide.ax_1_6`; `Shadow.leaf_shape._native.bv_decide.ax_1_7`; `Shadow.page_eq_of_index._native.bv_decide.ax_1_7` |
| `pool_access_inside` | `Shadow.desc_bits._native.bv_decide.ax_1_<n>` for `n` = 12, 17, 22 |
| `coverage_fill` | `l1_shape._native.bv_decide.ax_1_42`; `Shadow.desc_bits._native.bv_decide.ax_1_<n>` for `n` = 12, 17, 22; `Shadow.desc_low._native.bv_decide.ax_1_6`; `Shadow.leaf_shape._native.bv_decide.ax_1_7`; `Shadow.page_eq_of_index._native.bv_decide.ax_1_7` |
| `coverage_clearRange` | `Shadow.desc_bits._native.bv_decide.ax_1_<n>` for `n` = 12, 17, 22; `Shadow.desc_low._native.bv_decide.ax_1_6`; `Shadow.page_base._native.bv_decide.ax_1_5` |
| `coverage_clearAll` | `Shadow.desc_bits._native.bv_decide.ax_1_<n>` for `n` = 12, 17, 22 |
| `merge_widens` | none |
| `words_widens` | none |
| `walks_in_pool` | `l1_inside._native.bv_decide.ax_1_42`; `l1_shape._native.bv_decide.ax_1_42`; `Shadow.desc_bits._native.bv_decide.ax_1_<n>` for `n` = 12, 17, 22; `Shadow.desc_low._native.bv_decide.ax_1_6`; `Shadow.leaf_shape._native.bv_decide.ax_1_7` |
| `walks_from_root` | `l1_inside._native.bv_decide.ax_1_42`; `l1_shape._native.bv_decide.ax_1_42`; `Shadow.desc_bits._native.bv_decide.ax_1_<n>` for `n` = 12, 17, 22; `Shadow.desc_low._native.bv_decide.ax_1_6`; `Shadow.leaf_shape._native.bv_decide.ax_1_7` |
| `fill_old_walks` | `l1_inside._native.bv_decide.ax_1_42`; `l1_shape._native.bv_decide.ax_1_42`; `Shadow.desc_bits._native.bv_decide.ax_1_<n>` for `n` = 12, 17, 22; `Shadow.desc_low._native.bv_decide.ax_1_6`; `Shadow.leaf_shape._native.bv_decide.ax_1_7`; `Shadow.page_eq_of_index._native.bv_decide.ax_1_7` |
| `clears_old_walks` | `l1_inside._native.bv_decide.ax_1_42`; `l1_shape._native.bv_decide.ax_1_42`; `Shadow.desc_bits._native.bv_decide.ax_1_<n>` for `n` = 12, 17, 22; `Shadow.desc_low._native.bv_decide.ax_1_6`; `Shadow.leaf_shape._native.bv_decide.ax_1_7`; `Shadow.page_base._native.bv_decide.ax_1_5`; `Shadow.page_eq_of_index._native.bv_decide.ax_1_7` |
| `RSys.reach_rgood` | `covers_hits._native.bv_decide.ax_1_5`; `entry_addr._native.bv_decide.ax_1_<n>` for `n` = 5, 10; `index_le._native.bv_decide.ax_1_5`; `kernelLeaf_of_kwEnd._native.bv_decide.ax_1_41`; `l1_inside._native.bv_decide.ax_1_42`; `l1_rights._native.bv_decide.ax_1_<n>` for `n` = 42, 47, 52; `l1_shape._native.bv_decide.ax_1_42`; `l2_ttbr_roots._native.bv_decide.ax_1_16`; `pte_table._native.bv_decide.ax_1_<n>` for `n` = 40, 45; `Hw.asPage_page._native.bv_decide.ax_1_10`; `Shadow.bit0_of_isLeaf._native.bv_decide.ax_1_<n>` for `n` = 5, 10; `Shadow.bit0_of_isTable._native.bv_decide.ax_1_5`; `Shadow.clearIn_gone._native.bv_decide.ax_1_11`; `Shadow.clearRange_clears._native.bv_decide.ax_1_<n>` for `n` = 5, 11; `Shadow.desc_bits._native.bv_decide.ax_1_<n>` for `n` = 12, 17, 22; `Shadow.desc_low._native.bv_decide.ax_1_6`; `Shadow.index_untag._native.bv_decide.ax_1_<n>` for `n` = 10, 15, 20, 25; `Shadow.leafOf_page._native.bv_decide.ax_1_<n>` for `n` = 8, 13, 18, 23; `Shadow.leaf_shape._native.bv_decide.ax_1_7`; `Shadow.page_base._native.bv_decide.ax_1_5`; `Shadow.page_eq_of_index._native.bv_decide.ax_1_7`; `Shadow.untag_va._native.bv_decide.ax_1_8`; `Shadow.walk_leaf._native.bv_decide.ax_1_7` |
| `RSys.own_new` | `covers_hits._native.bv_decide.ax_1_5`; `l1_inside._native.bv_decide.ax_1_42`; `l1_shape._native.bv_decide.ax_1_42`; `l2_ttbr_roots._native.bv_decide.ax_1_16`; `Hw.asPage_page._native.bv_decide.ax_1_10`; `Shadow.bit0_of_isLeaf._native.bv_decide.ax_1_<n>` for `n` = 5, 10; `Shadow.bit0_of_isTable._native.bv_decide.ax_1_5`; `Shadow.desc_bits._native.bv_decide.ax_1_<n>` for `n` = 12, 17, 22; `Shadow.desc_low._native.bv_decide.ax_1_6`; `Shadow.index_untag._native.bv_decide.ax_1_<n>` for `n` = 10, 15, 20, 25; `Shadow.leafOf_page._native.bv_decide.ax_1_<n>` for `n` = 8, 13, 18, 23; `Shadow.leaf_shape._native.bv_decide.ax_1_7`; `Shadow.untag_va._native.bv_decide.ax_1_8`; `Shadow.walk_leaf._native.bv_decide.ax_1_7` |
| `Smp.reach_view` | `covers_hits._native.bv_decide.ax_1_5`; `entry_addr._native.bv_decide.ax_1_<n>` for `n` = 5, 10; `index_le._native.bv_decide.ax_1_5`; `kernelLeaf_of_kwEnd._native.bv_decide.ax_1_41`; `l1_inside._native.bv_decide.ax_1_42`; `l1_rights._native.bv_decide.ax_1_<n>` for `n` = 42, 47, 52; `l1_shape._native.bv_decide.ax_1_42`; `l2_ttbr_roots._native.bv_decide.ax_1_16`; `pte_table._native.bv_decide.ax_1_<n>` for `n` = 40, 45; `Hw.asPage_page._native.bv_decide.ax_1_10`; `Shadow.bit0_of_isLeaf._native.bv_decide.ax_1_<n>` for `n` = 5, 10; `Shadow.bit0_of_isTable._native.bv_decide.ax_1_5`; `Shadow.clearIn_gone._native.bv_decide.ax_1_11`; `Shadow.clearRange_clears._native.bv_decide.ax_1_<n>` for `n` = 5, 11; `Shadow.desc_bits._native.bv_decide.ax_1_<n>` for `n` = 12, 17, 22; `Shadow.desc_low._native.bv_decide.ax_1_6`; `Shadow.index_untag._native.bv_decide.ax_1_<n>` for `n` = 10, 15, 20, 25; `Shadow.leafOf_page._native.bv_decide.ax_1_<n>` for `n` = 8, 13, 18, 23; `Shadow.leaf_shape._native.bv_decide.ax_1_7`; `Shadow.page_base._native.bv_decide.ax_1_5`; `Shadow.page_eq_of_index._native.bv_decide.ax_1_7`; `Shadow.untag_va._native.bv_decide.ax_1_8`; `Shadow.walk_leaf._native.bv_decide.ax_1_7` |
| `l3_no_stale` | `covers_hits._native.bv_decide.ax_1_5`; `entry_addr._native.bv_decide.ax_1_<n>` for `n` = 5, 10; `index_le._native.bv_decide.ax_1_5`; `kernelLeaf_of_kwEnd._native.bv_decide.ax_1_41`; `l1_inside._native.bv_decide.ax_1_42`; `l1_rights._native.bv_decide.ax_1_<n>` for `n` = 42, 47, 52; `l1_shape._native.bv_decide.ax_1_42`; `l2_ttbr_roots._native.bv_decide.ax_1_16`; `pte_table._native.bv_decide.ax_1_<n>` for `n` = 40, 45; `Hw.asPage_page._native.bv_decide.ax_1_10`; `Shadow.bit0_of_isLeaf._native.bv_decide.ax_1_<n>` for `n` = 5, 10; `Shadow.bit0_of_isTable._native.bv_decide.ax_1_5`; `Shadow.clearIn_gone._native.bv_decide.ax_1_11`; `Shadow.clearRange_clears._native.bv_decide.ax_1_<n>` for `n` = 5, 11; `Shadow.desc_bits._native.bv_decide.ax_1_<n>` for `n` = 12, 17, 22; `Shadow.desc_low._native.bv_decide.ax_1_6`; `Shadow.index_untag._native.bv_decide.ax_1_<n>` for `n` = 10, 15, 20, 25; `Shadow.leafOf_page._native.bv_decide.ax_1_<n>` for `n` = 8, 13, 18, 23; `Shadow.leaf_shape._native.bv_decide.ax_1_7`; `Shadow.page_base._native.bv_decide.ax_1_5`; `Shadow.page_eq_of_index._native.bv_decide.ax_1_7`; `Shadow.untag_va._native.bv_decide.ax_1_8`; `Shadow.walk_leaf._native.bv_decide.ax_1_7` |
| `l3_remap_reset` | `covers_hits._native.bv_decide.ax_1_5`; `entry_addr._native.bv_decide.ax_1_<n>` for `n` = 5, 10; `index_le._native.bv_decide.ax_1_5`; `kernelLeaf_of_kwEnd._native.bv_decide.ax_1_41`; `l1_inside._native.bv_decide.ax_1_42`; `l1_rights._native.bv_decide.ax_1_<n>` for `n` = 42, 47, 52; `l1_shape._native.bv_decide.ax_1_42`; `l2_ttbr_roots._native.bv_decide.ax_1_16`; `pte_table._native.bv_decide.ax_1_<n>` for `n` = 40, 45; `Hw.asPage_page._native.bv_decide.ax_1_10`; `Shadow.bit0_of_isLeaf._native.bv_decide.ax_1_<n>` for `n` = 5, 10; `Shadow.bit0_of_isTable._native.bv_decide.ax_1_5`; `Shadow.clearIn_gone._native.bv_decide.ax_1_11`; `Shadow.clearRange_clears._native.bv_decide.ax_1_<n>` for `n` = 5, 11; `Shadow.desc_bits._native.bv_decide.ax_1_<n>` for `n` = 12, 17, 22; `Shadow.desc_low._native.bv_decide.ax_1_6`; `Shadow.index_untag._native.bv_decide.ax_1_<n>` for `n` = 10, 15, 20, 25; `Shadow.leafOf_page._native.bv_decide.ax_1_<n>` for `n` = 8, 13, 18, 23; `Shadow.leaf_shape._native.bv_decide.ax_1_7`; `Shadow.page_base._native.bv_decide.ax_1_5`; `Shadow.page_eq_of_index._native.bv_decide.ax_1_7`; `Shadow.untag_va._native.bv_decide.ax_1_8`; `Shadow.walk_leaf._native.bv_decide.ax_1_7` |
| `l3_owing_walks` | `covers_hits._native.bv_decide.ax_1_5`; `entry_addr._native.bv_decide.ax_1_<n>` for `n` = 5, 10; `index_le._native.bv_decide.ax_1_5`; `kernelLeaf_of_kwEnd._native.bv_decide.ax_1_41`; `l1_inside._native.bv_decide.ax_1_42`; `l1_rights._native.bv_decide.ax_1_<n>` for `n` = 42, 47, 52; `l1_shape._native.bv_decide.ax_1_42`; `l2_ttbr_roots._native.bv_decide.ax_1_16`; `pte_table._native.bv_decide.ax_1_<n>` for `n` = 40, 45; `Hw.asPage_page._native.bv_decide.ax_1_10`; `Shadow.bit0_of_isLeaf._native.bv_decide.ax_1_<n>` for `n` = 5, 10; `Shadow.bit0_of_isTable._native.bv_decide.ax_1_5`; `Shadow.clearIn_gone._native.bv_decide.ax_1_11`; `Shadow.clearRange_clears._native.bv_decide.ax_1_<n>` for `n` = 5, 11; `Shadow.desc_bits._native.bv_decide.ax_1_<n>` for `n` = 12, 17, 22; `Shadow.desc_low._native.bv_decide.ax_1_6`; `Shadow.index_untag._native.bv_decide.ax_1_<n>` for `n` = 10, 15, 20, 25; `Shadow.leafOf_page._native.bv_decide.ax_1_<n>` for `n` = 8, 13, 18, 23; `Shadow.leaf_shape._native.bv_decide.ax_1_7`; `Shadow.page_base._native.bv_decide.ax_1_5`; `Shadow.page_eq_of_index._native.bv_decide.ax_1_7`; `Shadow.untag_va._native.bv_decide.ax_1_8`; `Shadow.walk_leaf._native.bv_decide.ax_1_7` |
| `l3_legal_tlb` | `covers_hits._native.bv_decide.ax_1_5`; `entry_addr._native.bv_decide.ax_1_<n>` for `n` = 5, 10; `index_le._native.bv_decide.ax_1_5`; `kernelLeaf_of_kwEnd._native.bv_decide.ax_1_41`; `l1_inside._native.bv_decide.ax_1_42`; `l1_rights._native.bv_decide.ax_1_<n>` for `n` = 42, 47, 52; `l1_shape._native.bv_decide.ax_1_42`; `l2_ttbr_roots._native.bv_decide.ax_1_16`; `pte_table._native.bv_decide.ax_1_<n>` for `n` = 40, 45; `Hw.asPage_page._native.bv_decide.ax_1_10`; `Shadow.bit0_of_isLeaf._native.bv_decide.ax_1_<n>` for `n` = 5, 10; `Shadow.bit0_of_isTable._native.bv_decide.ax_1_5`; `Shadow.clearIn_gone._native.bv_decide.ax_1_11`; `Shadow.clearRange_clears._native.bv_decide.ax_1_<n>` for `n` = 5, 11; `Shadow.desc_bits._native.bv_decide.ax_1_<n>` for `n` = 12, 17, 22; `Shadow.desc_low._native.bv_decide.ax_1_6`; `Shadow.index_untag._native.bv_decide.ax_1_<n>` for `n` = 10, 15, 20, 25; `Shadow.leafOf_page._native.bv_decide.ax_1_<n>` for `n` = 8, 13, 18, 23; `Shadow.leaf_shape._native.bv_decide.ax_1_7`; `Shadow.page_base._native.bv_decide.ax_1_5`; `Shadow.page_eq_of_index._native.bv_decide.ax_1_7`; `Shadow.untag_va._native.bv_decide.ax_1_8`; `Shadow.walk_leaf._native.bv_decide.ax_1_7` |
| `ring_protocol` | none |
| `would_relevel_exact` | none |
| `Shadow.fill_relevels` | `Shadow.desc_bits._native.bv_decide.ax_1_<n>` for `n` = 12, 17, 22 |
| `fill_keeps_levels` | `Shadow.desc_bits._native.bv_decide.ax_1_<n>` for `n` = 12, 17, 22 |
| `words_round_trip` | none |
| `ring_fill_walks` | `l1_inside._native.bv_decide.ax_1_42`; `l1_shape._native.bv_decide.ax_1_42`; `Shadow.bit0_of_isLeaf._native.bv_decide.ax_1_<n>` for `n` = 5, 10; `Shadow.bit0_of_isTable._native.bv_decide.ax_1_5`; `Shadow.desc_bits._native.bv_decide.ax_1_<n>` for `n` = 12, 17, 22; `Shadow.desc_low._native.bv_decide.ax_1_6`; `Shadow.index_untag._native.bv_decide.ax_1_<n>` for `n` = 10, 15, 20, 25; `Shadow.leaf_shape._native.bv_decide.ax_1_7`; `Shadow.page_eq_of_index._native.bv_decide.ax_1_7`; `Shadow.untag_va._native.bv_decide.ax_1_8`; `Shadow.walk_leaf._native.bv_decide.ax_1_7` |
| `ring_handover` | `l1_shape._native.bv_decide.ax_1_42`; `Shadow.desc_bits._native.bv_decide.ax_1_<n>` for `n` = 12, 17, 22; `Shadow.desc_low._native.bv_decide.ax_1_6`; `Shadow.leaf_shape._native.bv_decide.ax_1_7`; `Shadow.page_base._native.bv_decide.ax_1_5`; `Shadow.page_eq_of_index._native.bv_decide.ax_1_7` |
| `ring_quiet_owing_vm` | `l1_shape._native.bv_decide.ax_1_42`; `Shadow.desc_bits._native.bv_decide.ax_1_<n>` for `n` = 12, 17, 22; `Shadow.desc_low._native.bv_decide.ax_1_6`; `Shadow.leaf_shape._native.bv_decide.ax_1_7`; `Shadow.page_base._native.bv_decide.ax_1_5`; `Shadow.page_eq_of_index._native.bv_decide.ax_1_7` |
| `Shadow.stores_apply` | `Shadow.desc_bits._native.bv_decide.ax_1_<n>` for `n` = 12, 17, 22 |

## How to re-run

1. Install Lean's toolchain manager: `brew install elan-init`. The first `lake` command in
   `proofs/wall/` downloads the toolchain pinned in `proofs/wall/lean-toolchain`
   (`leanprover/lean4:v4.37.1`); the project has no other dependency.
2. In `proofs/wall/`: `lake build` checks the model, every proof and `example`, the axiom pins and
   the constant pins, and builds the vector writer. It prints no warning.
3. In `proofs/wall/`: `lake exe wall-vectors --check` regenerates every vector file in memory and
   exits 0 if each matches the committed one (1, naming the first file and line that differ,
   otherwise). `lake exe wall-vectors --dump <file> <case-id>` prints one case in full.
4. From the repository root: `cargo test -p wasmkernel-lane wall_` replays every vector file against
   the Rust code (no Lean needed). On arm64 macOS it includes the `src/vm.rs` tests and the remap
   test in `src/vcpu.rs`.