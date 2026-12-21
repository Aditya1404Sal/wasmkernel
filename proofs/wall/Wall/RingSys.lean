-- SPDX-License-Identifier: MIT
-- Copyright (C) 2026 unkernel contributors

import Wall.Stores
import Wall.System
import Wall.Ring

/-!
Ring mode: one CPU of the lane with its two vCPUs, the exit vCPU and the ring vCPU
(`crates/wasmkernel-lane/src/vcpu.rs`, `ring.rs`, `stub.rs`). Both translate with the CPU's one
TTBR0 (`Fence.vcpuTtbr0`) and share its data page; the ring state word and the TLB orders
published for the next resume live there.

The state holds the kernel's memory, the CPU's shadow and the TLB operation it owes, what the CPU's
TLBs and walk caches hold, a history of what happened on the CPU, the mode, the ring word, whether
the exit vCPU runs, where the ring vCPU is (parked, in the stub, at EL0), the TLB operation
published in the data page, and `seen`: the pool images a walk may read, newest first. Exit mode
alone is the case in which no step starts ring mode. A store to the tables is observable to walks
only after a DSB run by the PE that made it (Arm ARM (DDI 0487), D8.2.6, R_SPVBD). The host changes
the pool by 64-bit stores (`Wall/Stores.lean`): each host operation adds the image after each of its
stores to `seen`, and `none` for each `dsb ishst` it runs among them (`Op.acts`: `Shadow::alloc`'s,
`shadow.rs:789-794`, added in commit 6fe1b27, between a new table page's zeros and the store that
links it).
A fill reads one image of `seen`, each entry single-copy atomically (B2.2.1); a walk whose entries
come from different images is several fills, joined by the walk entries they cache. The host's
barriers keep walks from going back past them (`SeenFill`). `seen` becomes the current image alone
at a DSB after which no walk reads an older one: the kernel thread's `dsb ishst` before it answers
or hands over (`Runner::answer`, `vcpu.rs:712-717`, after the last pool and data-page store of the
event and before the answer's compare-and-swap or the hand's store), and at an exit entry the stub's
`dsb ishst` (`stub.rs:209`), on the PE of the host thread that made the stores. The `dsb ishst`
before `hv_vcpu_run` (`vcpu.rs:1023-1028`) covers only a move of that thread after it; a move
between the stores and a DSB rests on assumption 2 in docs/wall.md.

Steps: the host operations (only with the exit vCPU stopped, and the ring vCPU parked or spinning on
a posted or withdrawn event; fills only while no flush of the VM is owed, and, while the ring vCPU
is not parked, only ones that do not re-level); walks, at any time, whether or not a vCPU runs and
whether or not a flush of the VM is owed; the exit vCPU's entry, accesses and exit (in exit mode,
with the ring vCPU parked); the ring moves of `Ring.step` (hand, answer, take and resume, post,
withdraw, park, reclaim and stop); in ring mode, the publishing of a flush of the VM, which the exit
entry after the ring's leave then runs; the switch to ring mode; a reset with both vCPUs stopped;
the kernel's writes. Where the code's policy picks among these (the switch rule, the spin budget,
kicks), the model allows each.

`ring_handover` and `ring_quiet_owing_vm` hold in every reachable state.

Left out: the ring thread's fatal path (`post_fatal`, `ring.rs:488-496`), which posts and parks
with the word POSTED; the machine stops at the next `decode`, so no step follows it. If an event was
posted already, the thread only parks: an answer then stops the machine, and a recall is `withdraw`
and `park` in the other order. Walks read the
pool: copies of table entries a CPU may keep by physical address (allowed when
ID_AA64MMFR1_EL1.nTLBPA is 0) are not modelled.
-/

namespace Wall

namespace RSys

open Shadow (ROOT ENTRIES PoolView)
open Sys (Cpu Event ReadDuring owedOf upgradeOp StubRun)

/-- Which vCPU runs the CPU's EL0: the exit vCPU, or the ring vCPU of ring mode. -/
inductive Mode
  | exit
  | ring
  deriving DecidableEq, Repr

/-- Where the ring vCPU is: parked (its thread waits, it does not run), in the stub (it spins on a
posted event, or waits to take an answer), or at EL0. -/
inductive RingAt
  | parked
  | stub
  | el0
  deriving DecidableEq, Repr

/-- The CPU, its two vCPUs and what surrounds them. -/
structure State where
  /-- The memory's length and the kernel's memory. -/
  len : Word
  mem : Word → Word
  /-- The address space `set_pgd` last gave the CPU. -/
  pgd : Option Word
  shadow : Shadow.State
  /-- `Runner::pending`: the TLB operation owed besides the shadow's flags. -/
  pending : TlbOp
  /-- What the TLBs and walk caches hold. -/
  cache : Hw.Cache
  /-- What happened on the CPU, newest first. -/
  hist : List Event
  mode : Mode
  /-- The ring state word (`DataPage::ring_state`). -/
  word : Word
  /-- The exit vCPU runs (the stub or EL0). -/
  exitRun : Bool
  ring : RingAt
  /-- The TLB operation the data page's order words ask for (`Tlb.words` of it), not yet run. -/
  orders : TlbOp
  /-- The pool images a walk may read, newest first, from the current one back to the last DSB
  after which no walk reads an older one; `none` marks a host barrier among them. -/
  seen : List (Option Shadow.State)

/-- The orders `orders_left` reads back from the data page (`words_round_trip`). -/
def readback (o : TlbOp) : TlbOp := Tlb.ofWords ((Tlb.words o).raw [])

/-- What `prepare_entry` publishes: the orders left unrun, the pending operation and
`take_pending`, merged. -/
def State.toPublish (st : State) : TlbOp :=
  Tlb.merge (readback st.orders) (owedOf st.pending st.shadow)

/-- `prepare_entry`: the merged orders go to the data page. -/
def State.publish (st : State) : State :=
  { st with shadow := (Shadow.takePending st.shadow).1, pending := .none, orders := st.toPublish }

/-- The pool images after each store of `l` from `s`, and `none` for each barrier, newest
first. -/
def images (s : Shadow.State) (l : List Shadow.Act) : List (Option Shadow.State) :=
  (Shadow.actImages s l).reverse

/-- The host thread may change the pool and the data page: the exit vCPU is stopped, and the ring
vCPU is parked or spins on a posted or withdrawn event (`answer()` spins until one of those). -/
def HostFree (st : State) : Prop :=
  st.exitRun = false ∧ (st.ring = .parked ∨ st.word = Ring.POSTED ∨ st.word = Ring.WITHDRAWN)

/-- The CPU owes a flush of the VM (`Runner::owes_vm`): its pending operation, its shadow's
re-level flag, or the published orders ask for one. -/
def OwesVm (st : State) : Prop :=
  st.pending = .vm ∨ st.shadow.relevelled = true ∨ (Tlb.words st.orders).vmFlush = true

/-- The pool a CPU just made finds: `Shadow::new`'s empty lists over the pool's old words. -/
def oldPool (k : Cpu) (old : Array (Array Word)) : Shadow.State :=
  { Shadow.new k.pages k.poolIpa with pool := old }

/-- A CPU just made (`Runner::new`), over memory `mem` of `len` bytes: a new shadow over the pool's
old words (`Shadow::new` zeroes the root only), a pending flush of the VM, the cache as it was, exit
mode, the ring word idle, the ring vCPU parked and no published orders; its walks may read the
images in `seen`. -/
def State.fresh (k : Cpu) (len : Word) (mem : Word → Word) (old : Array (Array Word))
    (c : Hw.Cache) (hist : List Event) (seen : List (Option Shadow.State)) : State :=
  { len, mem, pgd := none, shadow := (oldPool k old).zero 0, pending := .vm, cache := c,
    hist := .reset :: hist, mode := .exit, word := Ring.IDLE, exitRun := false, ring := .parked,
    orders := .none, seen }

/-- The images a CPU's walks may read once it is made again over its pool: the ones they could read
before, and in front of them `Shadow::new`'s zeros in the root, one store after another. -/
def State.reseen (k : Cpu) (st : State) : List (Option Shadow.State) :=
  images (oldPool k st.shadow.pool) ((Shadow.zeroStores 0).map .store) ++ st.seen

/-- One fill (`Hw.Fill`) from an image in `seen`, and the floor it sets. The images newer than the
one read stay, and so do the older ones back to the first host barrier; those before that barrier
leave `seen`. The image read holds a store made after the barrier, so the walk ran after the
barrier, and from then on every walk sees the stores made before it: that order is assumption 3i in
docs/wall.md, not given by the manual (B2.3 leaves the order of a walk's reads open). Without the
floor, a walk continued below a link stored after a barrier, from a walk entry cached from it, could
read the linked page's words from before its zeros: a reused table page holds old words (a free-list
page its own level's, a page at or past `next` any level's after a re-level or a reset), not zeros.
Between two barriers a fill may read any image, in any order: the model needs no order in which the
walker sees the host's stores beyond what the barriers give. -/
inductive SeenFill (k : Cpu) :
    List (Option Shadow.State) → Hw.Cache → List (Option Shadow.State) → Hw.Cache → Prop
  | mk {newer older : List (Option Shadow.State)} {img : Shadow.State}
      {pool : Word → Option Word} {c c' : Hw.Cache} :
      PoolView img pool → Hw.Fill c pool k.root k.asid c' →
      SeenFill k (newer ++ some img :: older) c
        (newer ++ some img :: older.takeWhile (·.isSome)) c'

/-- Fills one after another, each from `seen` as the fills before it left it. -/
inductive SeenFills (k : Cpu) : List (Option Shadow.State) → Hw.Cache → Hw.Cache → Prop
  | done {seen : List (Option Shadow.State)} {c : Hw.Cache} : SeenFills k seen c c
  | fill {seen seen' : List (Option Shadow.State)} {c c' c'' : Hw.Cache} :
      SeenFill k seen c seen' c' → SeenFills k seen' c' c'' → SeenFills k seen c c''

/-- What the CPU, its two vCPUs, its two host threads and the kernel do. -/
inductive Own (k : Cpu) : State → State → Prop
  /-- A fill (`Runner::fill`): only while no flush of the VM is owed (`owes_vm`; else it returns
  and writes nothing), and, while the ring vCPU may walk, only one that would not re-level
  (`Runner::fill` stops the ring vCPU before any other, vcpu.rs `would_relevel`). -/
  | fill {st : State} {pgd va : Word} {a : Access} {ms : List (Word → Word)} {rd : Word → Word}
      {s' : Shadow.State} {r : Shadow.Fill} :
      HostFree st → ¬ OwesVm st → st.pgd = some pgd → ReadDuring (st.mem :: ms) rd →
      Shadow.fill (memOf st.len rd) st.len pgd va a st.shadow = (s', r) →
      (st.ring ≠ .parked → st.shadow.wouldRelevel va = false) →
      Own k st { st with
        mem := (st.mem :: ms).getLast (by simp)
        shadow := s'
        pending := Tlb.merge st.pending (upgradeOp r)
        hist := .fill st.len (st.mem :: ms) rd pgd :: st.hist
        seen := images st.shadow
          ((Shadow.Op.fill (memOf st.len rd) pgd va a).acts st.len st.shadow) ++ st.seen }
  /-- `kw_flush_tlb_range` (`Runner::flush`). -/
  | flush {st : State} {b e : Word} {s' : Shadow.State} {op : TlbOp} :
      HostFree st →
      (if e = 0 then Shadow.clearAll st.shadow else Shadow.clearRange b e st.shadow) = (s', op) →
      Own k st { st with
        shadow := s'
        pending := Tlb.merge st.pending op
        hist := .flush b e :: st.hist
        seen := images st.shadow
          ((if e = 0 then Shadow.Op.clearAll else .clearRange b e).acts st.len st.shadow) ++
            st.seen }
  /-- `kw_set_pgd` (`Runner::switch`). -/
  | setPgd {st : State} {pgd : Word} {s' : Shadow.State} {op : TlbOp} :
      HostFree st → Shadow.clearAll st.shadow = (s', op) →
      Own k st { st with
        shadow := s'
        pending := Tlb.merge st.pending op
        pgd := some pgd
        hist := .switch pgd :: st.hist
        seen := images st.shadow (Shadow.Op.clearAll.acts st.len st.shadow) ++ st.seen }
  /-- `prepare_entry`'s range clear of a code page past what the stub cleans per entry. -/
  | trimCode {st : State} {b e : Word} {s' : Shadow.State} {op : TlbOp} :
      HostFree st → Shadow.clearRange b e st.shadow = (s', op) →
      Own k st { st with
        shadow := s'
        pending := Tlb.merge st.pending op
        seen := images st.shadow ((Shadow.Op.clearRange b e).acts st.len st.shadow) ++ st.seen }
  /-- A CPU reset, with both vCPUs stopped: the CPU is made again over its pool (after a remap too,
  which needs every CPU gone, `Smp.Step.remap`). Its walks may still read every image they could
  before. -/
  | reset {st : State} (len : Word) (mem : Word → Word) :
      st.exitRun = false → st.ring = .parked →
      Own k st (State.fresh k len mem st.shadow.pool st.cache st.hist (st.reseen k))
  /-- The kernel, on any CPU, or EL0 writes the memory. -/
  | kernelWrite {st : State} (mem : Word → Word) : Own k st { st with mem }
  /-- The exit vCPU's entry (`Runner::enter`): `prepare_entry` publishes the merged orders, and the
  exit vCPU runs from `Lwk_resume`. Before the stub's `dsb ishst` the CPU may make any number of
  fills from `seen`, each as `hwFill` makes one; after it, the stub runs the orders with fills from
  the current image around them (`StubRun`), and EL0 runs. When the orders flush the VM, `enter`
  also sets TCR_EL1.EPD0 until that flush ran; the model does not use it. -/
  | enter {st : State} {c₁ c : Hw.Cache} :
      st.mode = .exit → st.ring = .parked → st.exitRun = false →
      SeenFills k st.seen st.cache c₁ →
      StubRun k st.shadow (Stub.entry (Tlb.words st.toPublish) k.asid) c₁ c →
      Own k st { st.publish with
        orders := .none, cache := c, exitRun := true, seen := [some st.publish.shadow] }
  /-- The CPU fills its TLBs and walk caches, from an image in `seen`. It may at any time: whether
  or not a vCPU runs, and whether or not a flush of the VM is owed. -/
  | hwFill {st : State} {seen : List (Option Shadow.State)} {c : Hw.Cache} :
      SeenFill k st.seen st.cache seen c →
      Own k st { st with cache := c, seen }
  /-- An exit of the exit vCPU. -/
  | exit {st : State} : st.exitRun = true → Own k st { st with exitRun := false }
  /-- EL0 of the running vCPU accesses `va` for `a`; the pool does not change while EL0 runs. -/
  | access {st : State} (pool : Word → Option Word) {va d : Word} {a : Access} :
      (st.exitRun = true ∨ st.ring = .el0) → PoolView st.shadow pool →
      Hw.Fetch st.cache pool k.root k.asid va d → (Arm.el0Page d).allows a = true →
      Own k st { st with hist := .access (untag va) a (d &&& Hw.ADDR) :: st.hist }
  /-- `start_ring`: ring mode starts with both vCPUs stopped and the word idle. -/
  | startRing {st : State} :
      st.mode = .exit → st.exitRun = false → st.ring = .parked → st.word = Ring.IDLE →
      Own k st { st with mode := .ring }
  /-- Ring mode's (5) for a parked ring vCPU: `prepare_entry`, the kernel thread's `dsb ishst`,
  the hand, and the ring thread runs the ring vCPU in the stub. Only orders without a flush of the
  VM (`publishVm` has the others). -/
  | hand {st : State} {w : Word} :
      st.mode = .ring → st.ring = .parked → st.exitRun = false →
      Ring.step st.word .kernel .hand = some w → (Tlb.words st.toPublish).vmFlush = false →
      Own k st { st.publish with word := w, ring := .stub, seen := [some st.publish.shadow] }
  /-- Ring mode's (5) for a posted event: `prepare_entry`, the `dsb ishst`, the answer. -/
  | answer {st : State} {w : Word} :
      st.mode = .ring → st.exitRun = false →
      Ring.step st.word .kernel .answer = some w → (Tlb.words st.toPublish).vmFlush = false →
      Own k st { st.publish with word := w, seen := [some st.publish.shadow] }
  /-- The answer's compare-and-swap finds the event withdrawn: the orders stay in the data page,
  unrun, for the exit entry to merge. -/
  | answerLost {st : State} :
      st.mode = .ring → st.exitRun = false → st.word = Ring.WITHDRAWN →
      (Tlb.words st.toPublish).vmFlush = false →
      Own k st { st.publish with seen := [some st.publish.shadow] }
  /-- Ring mode's (5) for orders that flush the VM: `prepare_entry` has published them, so from here
  only the data page owes the flush, and the kernel thread runs no entry. It leaves the ring
  (`leave_ring`: `withdraw`, `park` and `reclaimStop`, `vcpu.rs:364-370`), and the orders
  stay unrun until the exit entry merges them; the kernel may run, and the host fill and flush,
  before that. No barrier runs, so `seen` stays. -/
  | publishVm {st : State} :
      st.mode = .ring → HostFree st → (Tlb.words st.toPublish).vmFlush = true → Own k st st.publish
  /-- The ring vCPU takes the answer and resumes: the stub's `dsb ishst`, then its orders with
  fills around them, and EL0 runs. That DSB
  runs on the ring vCPU's PE, so it leaves `seen` as it is; the answer's DSB already cut it to
  the published image, and no host store comes between the answer and the take. -/
  | takeResume {st : State} {w : Word} {c : Hw.Cache} :
      st.ring = .stub → Ring.step st.word .vcpu .take = some w →
      StubRun k st.shadow (Stub.entry (Tlb.words st.orders) k.asid) st.cache c →
      Own k st { st with word := w, ring := .el0, orders := .none, cache := c }
  /-- The ring vCPU's EL0 stops and the event is posted (by the stub, or by the ring thread for an
  exit the stub could not post). -/
  | post {st : State} {w : Word} :
      st.ring = .el0 → Ring.step st.word .vcpu .post = some w →
      Own k st { st with word := w, ring := .stub }
  /-- Either side withdraws a posted event. -/
  | withdraw {st : State} {w : Word} (a : Ring.Actor) :
      Ring.step st.word a .withdraw = some w → Own k st { st with word := w }
  /-- The ring vCPU stops after a withdraw, and its thread parks. -/
  | park {st : State} :
      st.ring = .stub → st.word = Ring.WITHDRAWN → Own k st { st with ring := .parked }
  /-- `leave_ring` and `stop_ring`: with the ring vCPU parked, the kernel thread reclaims a
  withdrawn event (or finds the word idle) and goes back to exit mode. -/
  | reclaimStop {st : State} :
      st.mode = .ring → st.ring = .parked → st.exitRun = false →
      (st.word = Ring.WITHDRAWN ∨ st.word = Ring.IDLE) →
      Own k st { st with mode := .exit, word := Ring.IDLE }

/-- What can happen to the CPU: its own steps, and the rest of the lane's. Other CPUs, and walks
through TTBR1, add only entries this CPU's EL0 can never use, except that they may add any leaf
entry while this CPU owes a flush of the VM, which removes it; and any entry may leave. In this
one-CPU model that is a premise; `Wall/Smp.lean` proves it of the lane's other CPUs, which add only
entries of their own ASID and, once a CPU of the lane has flushed the VM, no global leaf
(`own_new`). -/
inductive Step (k : Cpu) : State → State → Prop
  | own {st st' : State} : Own k st st' → Step k st st'
  | others {st : State} {c : Hw.Cache} :
      (∀ e ∈ c.leaves, e ∈ st.cache.leaves ∨ ¬ Sys.SeenLeaf k e ∨ OwesVm st) →
      (∀ w ∈ c.walks, w ∈ st.cache.walks ∨ ¬ Sys.SeenWalk k w) →
      Step k st { st with cache := c }

/-- The states a CPU reaches from being made, over any memory, any old words in its pool and
anything in the TLBs and walk caches. -/
inductive Reach (k : Cpu) : State → Prop
  | init (len : Word) (mem : Word → Word) (old : Array (Array Word)) (c : Hw.Cache) :
      old.size = k.pages → (∀ q ∈ old, q.size = ENTRIES) →
      Reach k (State.fresh k len mem old c [] [some ((oldPool k old).zero 0)])
  | step {st st' : State} : Reach k st → Step k st st' → Reach k st'

/-! What every reachable state keeps. -/

/-- The invariant: the shadow's, the pool's place, the two modes, and no live vCPU while a flush
of the VM is owed. -/
structure Good (k : Cpu) (st : State) : Prop where
  inv : Shadow.Inv st.len st.shadow
  ipa : st.shadow.poolIpa = k.poolIpa
  pages : st.shadow.pages = k.pages
  exitMode : st.exitRun = true → st.mode = .exit ∧ st.ring = .parked
  ringMode : st.ring ≠ .parked → st.mode = .ring ∧ st.exitRun = false
  quiet : OwesVm st → st.ring = .parked ∧ st.exitRun = false

theorem merge_vm_right (a : TlbOp) : Tlb.merge a .vm = .vm := by
  cases a <;> rfl

theorem merge_vm_left (b : TlbOp) : Tlb.merge .vm b = .vm := by
  cases b <;> rfl

theorem merge_ne_vm {a b : TlbOp} (ha : a ≠ .vm) (hb : b ≠ .vm) : Tlb.merge a b ≠ .vm := by
  cases a <;> cases b <;> simp_all [Tlb.merge] <;> split <;> simp

theorem words_vm {o : TlbOp} : (Tlb.words o).vmFlush = true ↔ o = .vm := by
  cases o with
  | pages p =>
    simp only [Tlb.words, reduceCtorEq, iff_false]
    split <;> simp
  | _ => simp [Tlb.words]

theorem readback_vm : readback .vm = .vm := rfl

theorem upgradeOp_ne_vm (r : Shadow.Fill) : upgradeOp r ≠ .vm := by
  cases r <;> simp [upgradeOp]

theorem clearAll_ne_vm (s : Shadow.State) : (Shadow.clearAll s).2 ≠ .vm := by
  unfold Shadow.clearAll
  split <;> simp

theorem clearRange_ne_vm (b e : Word) (s : Shadow.State) : (Shadow.clearRange b e s).2 ≠ .vm := by
  have key : ∀ c : Shadow.Cleared, (if c.n == 0 then TlbOp.none
      else if c.n > Shadow.TLBI_PAGES then TlbOp.asid else TlbOp.pages c.pages.toList) ≠ .vm := by
    intro c
    split
    · simp
    · split <;> simp
  unfold Shadow.clearRange
  split
  · simp
  · dsimp only
    split <;> exact key _

/-- A state that owes a flush of the VM publishes one. -/
theorem toPublish_vm {st : State} (h : OwesVm st) : st.toPublish = .vm := by
  unfold State.toPublish owedOf
  rcases h with h | h | h
  · rw [h, merge_vm_left, merge_vm_right]
  · have e : (Shadow.takePending st.shadow).2 = .vm := by simp [Shadow.takePending, h]
    rw [e, merge_vm_right, merge_vm_right]
  · rw [words_vm.mp h, readback_vm, merge_vm_left]

theorem merge_eq_vm {x y : TlbOp} (h : Tlb.merge x y = .vm) : x = .vm ∨ y = .vm := by
  cases x <;> cases y <;> first | exact Or.inl rfl | exact Or.inr rfl | cases h |
    (rw [Tlb.merge_pages] at h; split at h <;> cases h)

/-- A state that publishes a flush of the VM owes one. -/
theorem owes_of_toPublish {st : State} (h : st.toPublish = .vm) : OwesVm st := by
  unfold State.toPublish at h
  rcases merge_eq_vm h with h | h
  · right; right
    have hw := (words_round_trip.1 st.orders []).2.2.1
    have hr : readback st.orders = .vm := h
    unfold readback at hr
    rw [hr] at hw
    rw [← hw]
    rfl
  · rcases Sys.vm_owed h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

theorem good_fresh (k : Cpu) (len : Word) (mem : Word → Word) (old : Array (Array Word))
    (c : Hw.Cache) (hist : List Event) (seen : List (Option Shadow.State))
    (hsize : old.size = k.pages) (hrows : ∀ q ∈ old, q.size = ENTRIES) :
    Good k (State.fresh k len mem old c hist seen) :=
  ⟨(inv_new len k.poolIpa k.pages old k.pages_gt hsize hrows k.ipa_aligned k.ipa_end).1, rfl, rfl,
    (fun h => by cases h), (fun h => absurd rfl h), fun _ => ⟨rfl, rfl⟩⟩

/-- A host operation keeps `Good`: it keeps the invariant and the pool's place, leaves the modes
and the vCPUs as they were, and owes no flush of the VM it did not owe, while the ring vCPU may
walk. -/
theorem good_host {k : Cpu} {st st' : State} (hg : Good k st) (hfree : HostFree st)
    (hinv : Shadow.Inv st'.len st'.shadow) (hipa : st'.shadow.poolIpa = st.shadow.poolIpa)
    (hpages : st'.shadow.pages = st.shadow.pages) (hmode : st'.mode = st.mode)
    (hring : st'.ring = st.ring) (hrun : st'.exitRun = st.exitRun)
    (hq : st.ring ≠ .parked → ¬ OwesVm st → ¬ OwesVm st') : Good k st' := by
  refine ⟨hinv, hipa.trans hg.ipa, hpages.trans hg.pages, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [hrun, hfree.1] at h
    cases h
  · rw [hring] at h
    obtain ⟨h1, h2⟩ := hg.ringMode h
    exact ⟨hmode.trans h1, hrun.trans h2⟩
  · rw [hring, hrun]
    by_cases hp : st.ring = .parked
    · exact ⟨hp, hfree.1⟩
    · exact absurd h (hq hp fun ho => hp (hg.quiet ho).1)

/-- Every step keeps `Good`. -/
theorem good_step {k : Cpu} {st st' : State} (hg : Good k st) (hs : Step k st st') :
    Good k st' := by
  cases hs with
  | others _ _ => exact ⟨hg.inv, hg.ipa, hg.pages, hg.exitMode, hg.ringMode, hg.quiet⟩
  | own ho =>
    cases ho with
    | @fill pgd va a ms rd s' r hfree _ _ _ hf hrl =>
      obtain ⟨hinv', -, -, hipa, hpages, -⟩ := Shadow.fill_spec (memOf st.len rd) pgd va a hg.inv hf
      refine good_host hg hfree hinv' hipa hpages rfl rfl rfl fun hp hn ho => hn ?_
      have hkeep := (fill_keeps_levels hg.inv (memOf st.len rd) pgd va a (hrl hp)).2.1
      rw [hf] at hkeep
      rcases ho with h | h | h
      · exfalso
        refine merge_ne_vm (fun e => hn (Or.inl e)) (upgradeOp_ne_vm r) h
      · exact Or.inr (Or.inl (hkeep.symm.trans h))
      · exact Or.inr (Or.inr h)
    | @flush b e s' op hfree hc =>
      have hspec : Shadow.Inv st.len s' ∧ s'.poolIpa = st.shadow.poolIpa ∧
          s'.pages = st.shadow.pages ∧ s'.relevelled = st.shadow.relevelled ∧ op ≠ .vm := by
        by_cases he : e = 0
        · rw [ite_eq_left he] at hc
          have h1 : s' = (Shadow.clearAll st.shadow).1 := by rw [hc]
          have h2 : op = (Shadow.clearAll st.shadow).2 := by rw [hc]
          obtain ⟨-, -, -, -, hipa, hpages, -, hrl, -⟩ := Shadow.clearAll_spec hg.inv.core
          have hi := (inv_clearAll hg.inv hc).1
          subst h1 h2
          exact ⟨hi, hipa, hpages, hrl, clearAll_ne_vm _⟩
        · rw [ite_eq_right he] at hc
          have h1 : s' = (Shadow.clearRange b e st.shadow).1 := by rw [hc]
          have h2 : op = (Shadow.clearRange b e st.shadow).2 := by rw [hc]
          have hpo := Shadow.clearRange_poolOnly b e st.shadow
          have hi := (inv_clearRange b e hg.inv hc).1
          subst h1 h2
          exact ⟨hi, hpo.1, hpo.2.1, hpo.2.2.2.2.2.2, clearRange_ne_vm _ _ _⟩
      obtain ⟨hinv', hipa, hpages, hrl, hop⟩ := hspec
      refine good_host hg hfree hinv' hipa hpages rfl rfl rfl fun _ hn ho => hn ?_
      rcases ho with h | h | h
      · exact absurd h (merge_ne_vm (fun e => hn (Or.inl e)) hop)
      · exact Or.inr (Or.inl (hrl.symm.trans h))
      · exact Or.inr (Or.inr h)
    | @setPgd pgd s' op hfree hc =>
      obtain ⟨-, -, -, -, hipa, hpages, -, hrl, -⟩ := Shadow.clearAll_spec hg.inv.core
      rw [hc] at hipa hpages hrl
      have hop : op ≠ .vm := by have := clearAll_ne_vm st.shadow; rwa [hc] at this
      refine good_host hg hfree (inv_clearAll hg.inv hc).1 hipa hpages rfl rfl rfl
        fun _ hn ho => hn ?_
      rcases ho with h | h | h
      · exact absurd h (merge_ne_vm (fun e => hn (Or.inl e)) hop)
      · exact Or.inr (Or.inl (hrl.symm.trans h))
      · exact Or.inr (Or.inr h)
    | @trimCode b e s' op hfree hc =>
      have hpo := Shadow.clearRange_poolOnly b e st.shadow
      rw [hc] at hpo
      have hop : op ≠ .vm := by have := clearRange_ne_vm b e st.shadow; rwa [hc] at this
      refine good_host hg hfree (inv_clearRange b e hg.inv hc).1 hpo.1 hpo.2.1 rfl rfl rfl
        fun _ hn ho => hn ?_
      rcases ho with h | h | h
      · exact absurd h (merge_ne_vm (fun e => hn (Or.inl e)) hop)
      · exact Or.inr (Or.inl (hpo.2.2.2.2.2.2.symm.trans h))
      · exact Or.inr (Or.inr h)
    | reset len mem _ _ =>
      have hsh := hg.inv.1.shape
      exact good_fresh k len mem st.shadow.pool st.cache st.hist _ (hsh.poolSize.trans hg.pages)
        fun q hq => by
          obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hq
          exact hsh.pageSize i hi
    | kernelWrite mem => exact ⟨hg.inv, hg.ipa, hg.pages, hg.exitMode, hg.ringMode, hg.quiet⟩
    | enter hmode hring _ _ _ =>
      exact ⟨(inv_takePending hg.inv).1, hg.ipa, hg.pages, fun _ => ⟨hmode, hring⟩,
        fun h => absurd hring h, fun h => by
          rcases h with h | h | h
          · cases h
          · simp [State.publish, Shadow.takePending] at h
          · simp [Tlb.words] at h⟩
    | hwFill _ => exact ⟨hg.inv, hg.ipa, hg.pages, hg.exitMode, hg.ringMode, hg.quiet⟩
    | exit hrun =>
      refine ⟨hg.inv, hg.ipa, hg.pages, (fun h => by cases h), fun h => ⟨(hg.ringMode h).1, rfl⟩,
        fun h => ⟨(hg.quiet h).1, rfl⟩⟩
    | access _ _ _ _ _ => exact ⟨hg.inv, hg.ipa, hg.pages, hg.exitMode, hg.ringMode, hg.quiet⟩
    | startRing _ hrun hring _ =>
      exact ⟨hg.inv, hg.ipa, hg.pages, fun h => absurd (hrun ▸ h) (by simp),
        fun h => absurd hring h, fun _ => ⟨hring, hrun⟩⟩
    | hand hmode _ hrun _ hvm =>
      refine ⟨(inv_takePending hg.inv).1, hg.ipa, hg.pages, fun h => absurd (hrun ▸ h) (by simp),
        fun _ => ⟨hmode, hrun⟩, fun h => ?_⟩
      rcases h with h | h | h
      · cases h
      · simp [State.publish, Shadow.takePending] at h
      · rw [show (Tlb.words (st.publish.orders)).vmFlush = false from hvm] at h
        cases h
    | answer hmode hrun _ hvm =>
      refine ⟨(inv_takePending hg.inv).1, hg.ipa, hg.pages, fun h => absurd (hrun ▸ h) (by simp),
        fun h => ⟨hmode, hrun⟩, fun h => ?_⟩
      rcases h with h | h | h
      · cases h
      · simp [State.publish, Shadow.takePending] at h
      · rw [show (Tlb.words (st.publish.orders)).vmFlush = false from hvm] at h
        cases h
    | answerLost hmode hrun _ hvm =>
      refine ⟨(inv_takePending hg.inv).1, hg.ipa, hg.pages, fun h => absurd (hrun ▸ h) (by simp),
        fun h => ⟨hmode, hrun⟩, fun h => ?_⟩
      rcases h with h | h | h
      · cases h
      · simp [State.publish, Shadow.takePending] at h
      · rw [show (Tlb.words (st.publish.orders)).vmFlush = false from hvm] at h
        cases h
    | publishVm _ _ hvm =>
      have hq := hg.quiet (owes_of_toPublish (words_vm.mp hvm))
      exact ⟨(inv_takePending hg.inv).1, hg.ipa, hg.pages, hg.exitMode, hg.ringMode, fun _ => hq⟩
    | takeResume hring _ _ =>
      have hlive : st.ring ≠ .parked := by rw [hring]; simp
      refine ⟨hg.inv, hg.ipa, hg.pages, fun h => ?_, fun _ => hg.ringMode hlive, fun h => ?_⟩
      · rw [(hg.ringMode hlive).2] at h
        cases h
      · exfalso
        refine hlive (hg.quiet ?_).1
        rcases h with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · simp [Tlb.words] at h
    | post hring _ =>
      have hlive : st.ring ≠ .parked := by rw [hring]; simp
      exact ⟨hg.inv, hg.ipa, hg.pages, fun h => absurd (hg.ringMode hlive).2 (by rw [h]; simp),
        fun _ => hg.ringMode hlive, fun h => absurd (hg.quiet h).1 hlive⟩
    | withdraw _ _ => exact ⟨hg.inv, hg.ipa, hg.pages, hg.exitMode, hg.ringMode, hg.quiet⟩
    | park hring _ =>
      have hlive : st.ring ≠ .parked := by rw [hring]; simp
      exact ⟨hg.inv, hg.ipa, hg.pages, fun h => absurd (hg.ringMode hlive).2 (by rw [h]; simp),
        fun h => absurd rfl h, fun _ => ⟨rfl, (hg.ringMode hlive).2⟩⟩
    | reclaimStop _ hring hrun _ =>
      exact ⟨hg.inv, hg.ipa, hg.pages, fun h => absurd (hrun ▸ h) (by simp),
        fun h => absurd hring h, fun _ => ⟨hring, hrun⟩⟩

theorem reach_good {k : Cpu} {st : State} (h : Reach k st) : Good k st := by
  induction h with
  | init len mem old c hsize hrows => exact good_fresh k len mem old c [] _ hsize hrows
  | step _ hs ih => exact good_step ih hs

theorem take_eq {w w' : Word} (h : Ring.step w .vcpu .take = some w') :
    w = Ring.ANSWERED ∧ w' = Ring.IDLE := by
  simp only [Ring.step] at h
  split at h
  · rename_i hw
    cases h
    exact ⟨hw, rfl⟩
  · cases h

end RSys

open RSys in
/-- The hand-over between the CPU's two vCPUs needs no flush of its own. In every state the model
reaches: the exit vCPU runs only in exit mode with the ring vCPU parked, and the ring vCPU is live
only in ring mode with the exit vCPU stopped; the mode changes only with both stopped; both vCPUs
translate with the CPU's one TTBR0 (`Fence.vcpuTtbr0`, its pool's root and ASID `Fence.asid`); and
EL0 starts on either only through a resume that runs the orders published for it: the ring vCPU's
take and resume runs the published orders (`Stub.entry` of their words) after the stub's
`dsb ishst`, the exit vCPU's entry runs the orders it publishes, after fills from `seen` one after
another (`SeenFills`).

The local `tlbi aside1` the stub runs after a hand-over (`stub.rs:239-247`, asked for by the host
when the CPU's other vCPU ran last) is left out. It removes only entries of the CPU's own ASID; the
model has one cache for the CPU (`Hw.lean`), and leaving a TLBI out only lets that cache hold more,
so every theorem about what the cache may hold covers the code. -/
theorem ring_handover {k : Sys.Cpu} {st : RSys.State} (h : RSys.Reach k st) :
    (st.exitRun = true → st.mode = .exit ∧ st.ring = .parked) ∧
    (st.ring ≠ .parked → st.mode = .ring ∧ st.exitRun = false) ∧
    (∀ v, Fence.vcpuTtbr0 k.cpus k.cpu v = k.root) ∧
    ∀ st', RSys.Step k st st' →
      (st'.mode ≠ st.mode →
        st.exitRun = false ∧ st.ring = .parked ∧ st'.exitRun = false ∧ st'.ring = .parked) ∧
      (st.ring ≠ .el0 → st'.ring = .el0 →
        st.word = Ring.ANSWERED ∧ st'.word = Ring.IDLE ∧ st'.orders = .none ∧
        Sys.StubRun k st.shadow (Stub.entry (Tlb.words st.orders) k.asid) st.cache
          st'.cache) ∧
      (st.exitRun = false → st'.exitRun = true →
        st'.orders = .none ∧ ∃ c₁, RSys.SeenFills k st.seen st.cache c₁ ∧
          Sys.StubRun k st.shadow (Stub.entry (Tlb.words st.toPublish) k.asid) c₁ st'.cache) := by
  have hg := reach_good h
  refine ⟨hg.exitMode, hg.ringMode, fun _ => rfl, fun st' hs => ?_⟩
  have same : ∀ st' : RSys.State, st'.mode = st.mode → st'.ring = st.ring →
      st'.exitRun = st.exitRun →
      (st'.mode ≠ st.mode →
        st.exitRun = false ∧ st.ring = .parked ∧ st'.exitRun = false ∧ st'.ring = .parked) ∧
      (st.ring ≠ .el0 → st'.ring = .el0 →
        st.word = Ring.ANSWERED ∧ st'.word = Ring.IDLE ∧ st'.orders = .none ∧
        Sys.StubRun k st.shadow (Stub.entry (Tlb.words st.orders) k.asid) st.cache
          st'.cache) ∧
      (st.exitRun = false → st'.exitRun = true →
        st'.orders = .none ∧ ∃ c₁, RSys.SeenFills k st.seen st.cache c₁ ∧
          Sys.StubRun k st.shadow (Stub.entry (Tlb.words st.toPublish) k.asid) c₁ st'.cache) :=
    fun st' hm hr he => ⟨fun h => absurd hm h, fun h1 h2 => absurd (hr ▸ h2) h1,
      fun h1 h2 => by rw [he, h1] at h2; cases h2⟩
  cases hs with
  | others _ _ => exact same _ rfl rfl rfl
  | own ho =>
    cases ho with
    | fill => exact same _ rfl rfl rfl
    | flush => exact same _ rfl rfl rfl
    | setPgd => exact same _ rfl rfl rfl
    | trimCode => exact same _ rfl rfl rfl
    | reset len mem hrun hring =>
      exact ⟨fun _ => ⟨hrun, hring, rfl, rfl⟩, (fun _ h => by cases h), fun _ h => by cases h⟩
    | kernelWrite => exact same _ rfl rfl rfl
    | @enter c₁ c _ hring hrun hfi hstub =>
      refine ⟨fun h => absurd rfl h, fun _ h => ?_, fun _ _ => ⟨rfl, c₁, hfi, hstub⟩⟩
      have h' : st.ring = .el0 := h
      rw [hring] at h'
      cases h'
    | hwFill => exact same _ rfl rfl rfl
    | exit hrun =>
      exact ⟨fun h => absurd rfl h, fun h1 h2 => absurd h2 h1, fun _ h => by cases h⟩
    | access => exact same _ rfl rfl rfl
    | startRing _ hrun hring _ =>
      exact ⟨fun _ => ⟨hrun, hring, hrun, hring⟩, fun h1 h2 => absurd h2 (by rw [hring]; simp),
        fun h1 h2 => by rw [hrun] at h2; cases h2⟩
    | hand _ _ hrun _ _ =>
      refine ⟨fun h => absurd rfl h, (fun _ h => by cases h), fun _ h => ?_⟩
      have h' : st.exitRun = true := h
      rw [hrun] at h'
      cases h'
    | answer => exact same _ rfl rfl rfl
    | answerLost => exact same _ rfl rfl rfl
    | publishVm => exact same _ rfl rfl rfl
    | takeResume hring htake hstub =>
      obtain ⟨hw, hw'⟩ := take_eq htake
      exact ⟨fun h => absurd rfl h, fun _ _ => ⟨hw, hw', rfl, hstub⟩,
        fun h1 h2 => by rw [h1] at h2; cases h2⟩
    | post hring _ =>
      exact ⟨fun h => absurd rfl h, fun h1 _ => absurd hring h1,
        fun h1 h2 => by rw [h1] at h2; cases h2⟩
    | withdraw => exact same _ rfl rfl rfl
    | park hring _ =>
      exact ⟨fun h => absurd rfl h, (fun _ h => by cases h),
        fun h1 h2 => by rw [h1] at h2; cases h2⟩
    | reclaimStop _ hring hrun _ =>
      exact ⟨fun _ => ⟨hrun, hring, hrun, hring⟩, fun _ h => absurd h (by rw [hring]; simp),
        fun h1 h2 => by rw [h1] at h2; cases h2⟩

namespace RSys

open Sys (Cpu)

/-- The pool a CPU made again finds is the old one's, word for word. -/
theorem oldPool_same {k : Cpu} {st : State} (hg : Good k st) :
    (oldPool k st.shadow.pool).SamePool st.shadow := by
  refine ⟨?_, ?_, fun q j => ?_⟩
  · unfold oldPool Shadow.new
    exact hg.ipa.symm
  · unfold oldPool Shadow.new
    exact hg.pages.symm
  · unfold oldPool Shadow.State.load
    rfl

theorem zeroed_zero (s : Shadow.State) (p : Nat) : Shadow.Zeroed (s.zero p) s := by
  refine ⟨rfl, rfl, fun q j => ?_⟩
  rw [Shadow.State.load_zero]
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem zeroed_clearAll {len : Word} {s s' : Shadow.State} {op : TlbOp} (hinv : Shadow.Inv len s)
    (hc : Shadow.clearAll s = (s', op)) : Shadow.Zeroed s' s := by
  obtain rfl : (Shadow.clearAll s).1 = s' := by rw [hc]
  have h := Shadow.SamePool.symm (Shadow.clearAllStores_apply hinv.1.shape)
  exact (Shadow.SamePool.zeroed h).trans
    (Shadow.zeroed_of_zeros hinv.1.shape (Shadow.clearAllStores_zero s))

theorem zeroed_clearRange {len : Word} {s s' : Shadow.State} {op : TlbOp} {b e : Word}
    (hinv : Shadow.Inv len s) (hc : Shadow.clearRange b e s = (s', op)) : Shadow.Zeroed s' s := by
  obtain rfl : (Shadow.clearRange b e s).1 = s' := by rw [hc]
  rw [← (Shadow.clearRangeStores_spec b e s).1]
  exact Shadow.zeroed_of_zeros hinv.1.shape (Shadow.clearRangeStores_spec b e s).2

/-- While a flush of the VM is owed, no step writes anything but zeros into the pool: the host fills
nothing, and its clears, a reset's new root and the entry that runs the flush write zeros or
nothing. -/
theorem owing_zeroed {k : Cpu} {st st' : State} (hg : Good k st) (hv : OwesVm st)
    (hs : Step k st st') : Shadow.Zeroed st'.shadow st.shadow := by
  cases hs with
  | others _ _ => exact Shadow.Zeroed.refl _
  | own ho =>
    cases ho with
    | fill _ hn => exact absurd hv hn
    | @flush b e s' op _ hc =>
      by_cases he : e = 0
      · rw [ite_eq_left he] at hc
        exact zeroed_clearAll hg.inv hc
      · rw [ite_eq_right he] at hc
        exact zeroed_clearRange hg.inv hc
    | setPgd _ hc => exact zeroed_clearAll hg.inv hc
    | trimCode _ hc => exact zeroed_clearRange hg.inv hc
    | reset => exact (zeroed_zero _ 0).trans (Shadow.SamePool.zeroed (oldPool_same hg))
    | _ => exact ⟨rfl, rfl, fun _ _ => Or.inl rfl⟩

end RSys

open RSys in
/-- What happens while a flush of the VM is owed. In every state the model reaches, if the CPU owes
a flush of the VM (its pending operation, its shadow's re-level flag, or the published orders ask
for one), the ring vCPU is parked and the exit vCPU stopped; no step writes anything but zeros into
the pool; and the only step out of such a state that lets a vCPU run is the exit vCPU's entry, which
publishes a flush of the VM and runs TLBI VMALLE1IS before EL0: after it the CPU's cache holds only
what it filled after that flush, from the pool as it is, whatever it walked before. So between a
re-level, or the CPU's making, and the flush of the VM it queues, EL0 does not run, and each word of
the pool is its value from when the flush became owed, or 0. -/
theorem ring_quiet_owing_vm {k : Sys.Cpu} {st : RSys.State} (h : RSys.Reach k st)
    (hv : RSys.OwesVm st) :
    st.ring = .parked ∧ st.exitRun = false ∧
    ∀ st', RSys.Step k st st' → Shadow.Zeroed st'.shadow st.shadow ∧
      ((st'.exitRun = true ∨ st'.ring ≠ .parked) →
        st'.exitRun = true ∧ st'.ring = .parked ∧ st.toPublish = .vm ∧
        ∃ pool, Shadow.PoolView st.shadow pool ∧
          Hw.Fill Hw.Cache.empty pool k.root k.asid st'.cache) := by
  have hg := reach_good h
  obtain ⟨hring, hrun⟩ := hg.quiet hv
  refine ⟨hring, hrun, fun st' hs => ⟨owing_zeroed hg hv hs, fun hlive => ?_⟩⟩
  have stay : ∀ st' : RSys.State, st'.ring = st.ring → st'.exitRun = st.exitRun →
      (st'.exitRun = true ∨ st'.ring ≠ .parked) → False := fun st' hr he hl => by
    rcases hl with hl | hl
    · rw [he, hrun] at hl; cases hl
    · rw [hr] at hl; exact hl hring
  have hpub := toPublish_vm hv
  cases hs with
  | others _ _ => exact (stay _ rfl rfl hlive).elim
  | own ho =>
    cases ho with
    | fill => exact (stay _ rfl rfl hlive).elim
    | flush => exact (stay _ rfl rfl hlive).elim
    | setPgd => exact (stay _ rfl rfl hlive).elim
    | trimCode => exact (stay _ rfl rfl hlive).elim
    | reset =>
      rcases hlive with h | h
      · cases h
      · exact (h rfl).elim
    | kernelWrite => exact (stay _ rfl rfl hlive).elim
    | @enter c₁ c _ _ _ hfi hstub =>
      rw [hpub] at hstub
      exact ⟨rfl, hring, hpub, Sys.stub_vm_fill hstub⟩
    | hwFill => exact (stay _ rfl rfl hlive).elim
    | exit h' => rw [hrun] at h'; cases h'
    | access => exact (stay _ rfl rfl hlive).elim
    | startRing => exact (stay _ rfl rfl hlive).elim
    | hand _ _ _ _ hvm =>
      rw [hpub] at hvm
      cases hvm
    | answer => exact (stay _ rfl rfl hlive).elim
    | answerLost => exact (stay _ rfl rfl hlive).elim
    | publishVm => exact (stay _ rfl rfl hlive).elim
    | takeResume h' => rw [hring] at h'; cases h'
    | post h' => rw [hring] at h'; cases h'
    | withdraw => exact (stay _ rfl rfl hlive).elim
    | park h' => rw [hring] at h'; cases h'
    | reclaimStop => exact (stay _ rfl rfl hlive).elim

namespace RSysExample

open RSys

/-- CPU 0 of 2 with a four-page pool. -/
def k : Sys.Cpu := ⟨2, 0, 4, by decide, by decide, by decide, by decide⟩

/-- The CPU just made, over a 64 KiB memory. -/
def st0 : RSys.State :=
  RSys.State.fresh k 0x10000 (fun _ => 0) (Array.replicate 4 (Array.replicate 512 0))
    Hw.Cache.empty []
    [some ((oldPool k (Array.replicate 4 (Array.replicate 512 0))).zero 0)]

theorem reach0 : RSys.Reach k st0 :=
  .init _ _ _ _ (Array.size_replicate ..)
    (fun q hq => by rw [(Array.mem_replicate.mp hq).2, Array.size_replicate]; rfl)

/-- `ring_quiet_owing_vm` on the CPU just made, which owes a flush of the VM: neither vCPU runs,
and the step that lets one run is the exit entry that flushes the VM first. -/
example : st0.ring = .parked ∧ st0.exitRun = false ∧ st0.toPublish = .vm :=
  ⟨(ring_quiet_owing_vm reach0 (Or.inl rfl)).1, (ring_quiet_owing_vm reach0 (Or.inl rfl)).2.1,
    toPublish_vm (Or.inl rfl)⟩

/-- The same CPU switched to ring mode, with both vCPUs stopped and the word idle. -/
def st1 : RSys.State := { st0 with mode := .ring }

theorem reach1 : RSys.Reach k st1 := .step reach0 (.own (.startRing rfl rfl rfl rfl))

/-- `ring_handover` in ring mode: both vCPUs use the CPU's TTBR0, and a step that leaves ring mode
leaves both vCPUs stopped. -/
example : Fence.vcpuTtbr0 k.cpus k.cpu .ring = Fence.vcpuTtbr0 k.cpus k.cpu .exit ∧
    ∀ st', RSys.Step k st1 st' → st'.mode ≠ .ring → st'.exitRun = false ∧ st'.ring = .parked := by
  refine ⟨((ring_handover reach1).2.2.1 .ring).trans ((ring_handover reach1).2.2.1 .exit).symm,
    fun st' hs hm => ?_⟩
  obtain ⟨-, -, h3, h4⟩ := ((ring_handover reach1).2.2.2 st' hs).1 hm
  exact ⟨h3, h4⟩

/-- A new CPU's first entry under rings `on`: `prepare_entry` publishes the flush of the VM the CPU
owes, and the kernel thread leaves the ring without running it. -/
def st2 : RSys.State := { st1.publish with mode := .exit, word := Ring.IDLE }

theorem reach2 : RSys.Reach k st2 :=
  .step (.step reach1 (.own (.publishVm rfl ⟨rfl, Or.inl rfl⟩
      (words_vm.mpr (toPublish_vm (Or.inl rfl))))))
    (.own (.reclaimStop rfl rfl rfl (Or.inr rfl)))

/-- `ring_quiet_owing_vm` there: nothing is pending and the shadow has no flag, only the data page
owes the flush of the VM; no vCPU runs, every step only zeroes pool words, and the step that lets a
vCPU run is the exit entry, after whose TLBI VMALLE1IS the cache is filled anew. -/
example : st2.pending = .none ∧ st2.shadow.relevelled = false ∧ OwesVm st2 ∧
    st2.ring = .parked ∧ st2.exitRun = false ∧
    ∀ st', RSys.Step k st2 st' → Shadow.Zeroed st'.shadow st2.shadow ∧
      (st'.exitRun = true ∨ st'.ring ≠ .parked → ∃ pool, Shadow.PoolView st2.shadow pool ∧
        Hw.Fill Hw.Cache.empty pool k.root k.asid st'.cache) := by
  have hv : OwesVm st2 := Or.inr (Or.inr (words_vm.mpr (toPublish_vm (st := st1) (Or.inl rfl))))
  obtain ⟨h1, h2, h3⟩ := ring_quiet_owing_vm reach2 hv
  exact ⟨rfl, rfl, hv, h1, h2, fun st' hs => ⟨(h3 st' hs).1, fun hl => ((h3 st' hs).2 hl).2.2.2⟩⟩

end RSysExample

end Wall
