// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Shadow tables: arm64 stage-1 tables built leaf by leaf from the kernel's Sv48.

use std::ptr;
use std::sync::atomic::{AtomicU64, Ordering};

use crate::contract::AccessKind;
use crate::guestmem::GuestView;
use crate::layout::MAX_TLBI_PAGES;

const PAGE: u64 = 4096;
const PAGE_SHIFT: u32 = 12;
const ENTRIES: usize = 512;
/// kwemu numbers the root level 3 and the leaf table 0 (arm64 calls them 0 and 3).
const ROOT: u32 = 3;
/// User addresses lie below 2^48 (kw_emu.h:27-28).
const VA_BITS: u32 = 48;
/// One fill also maps the eligible data leaves of its aligned group of 64 (256 KiB, 6.6).
const BATCH: usize = 64;
/// Pages flushed one by one; more become one flush by ASID.
const TLBI_PAGES: usize = 32;
/// Table levels below the root, each with its own pages in the pool.
const LEVELS: usize = ROOT as usize;

/// Sv48 PTE bits (kw_emu.h:24-33).
mod pte {
    pub(super) const V: u64 = 1 << 0;
    pub(super) const R: u64 = 1 << 1;
    pub(super) const W: u64 = 1 << 2;
    pub(super) const X: u64 = 1 << 3;
    pub(super) const U: u64 = 1 << 4;
    pub(super) const A: u64 = 1 << 6;
    pub(super) const D: u64 = 1 << 7;
    pub(super) const PPN_SHIFT: u32 = 10;
    pub(super) const PPN_MASK: u64 = (1 << 44) - 1;
}

/// arm64 stage-1 descriptor bits, 4 KiB granule.
mod desc {
    pub(super) const VALID: u64 = 1;
    /// The type bits of a table descriptor above the last level and of a page descriptor at it.
    pub(super) const TYPE: u64 = 0b11;
    /// AttrIndx 0: MAIR_EL1's one attribute, normal write-back.
    pub(super) const ATTR_NORMAL: u64 = 0;
    pub(super) const AP_EL1_ONLY: u64 = 0;
    pub(super) const AP_EL0_RW: u64 = 0b01 << 6;
    pub(super) const AP_EL0_RO: u64 = 0b11 << 6;
    #[cfg(any(test, feature = "test-hooks"))]
    pub(super) const AP_MASK: u64 = 0b11 << 6;
    pub(super) const SH_INNER: u64 = 0b11 << 8;
    pub(super) const AF: u64 = 1 << 10;
    pub(super) const NG: u64 = 1 << 11;
    pub(super) const PXN: u64 = 1 << 53;
    pub(super) const UXN: u64 = 1 << 54;
    /// Output address, bits 12-47.
    pub(super) const OA: u64 = ((1 << 48) - 1) & !0xfff;
    /// What every shadow leaf carries besides its address, AP and UXN.
    pub(super) const LEAF: u64 = TYPE | ATTR_NORMAL | SH_INNER | AF | NG | PXN;
}

fn index(va: u64, level: u32) -> usize {
    ((va >> (PAGE_SHIFT + 9 * level)) & 511) as usize
}

fn pte_pa(e: u64) -> u64 {
    ((e >> pte::PPN_SHIFT) & pte::PPN_MASK) << PAGE_SHIFT
}

/// What the kernel's tables give a virtual address (kw_emu.h's rules): a leaf the shadow may
/// map, or nothing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Walk {
    Leaf {
        pa: u64,
        r: bool,
        w: bool,
        x: bool,
        d: bool,
    },
    Fault,
}

impl Walk {
    /// Whether kwemu lets `a` through this leaf (a write needs D).
    pub(crate) fn allows(&self, a: AccessKind) -> bool {
        match (*self, a) {
            (Walk::Leaf { r, .. }, AccessKind::Read) => r,
            (Walk::Leaf { w, d, .. }, AccessKind::Write) => w && d,
            (Walk::Leaf { x, .. }, AccessKind::Exec) => x,
            (Walk::Fault, _) => false,
        }
    }
}

/// Walks the kernel's tables at `pgd` for `va`, reading each level once, as kwemu does.
pub(crate) fn walk(m: &GuestView, pgd: u64, va: u64) -> Walk {
    leaf_entry(m, pgd, va).map_or(Walk::Fault, |(_, e)| kernel_leaf(m.len(), e))
}

/// The leaf table and the last-level entry for `va`, or None if the walk stops above them.
pub(crate) fn leaf_entry(m: &GuestView, pgd: u64, va: u64) -> Option<(u64, u64)> {
    if va >> VA_BITS != 0 {
        return None;
    }
    let mut table = pgd;
    for level in (1..=ROOT).rev() {
        let e = m.load_u64(table.checked_add(index(va, level) as u64 * 8)?)?;
        // Invalid, or a leaf above the last level (no huge pages).
        if e & pte::V == 0 || e & (pte::R | pte::W | pte::X) != 0 {
            return None;
        }
        table = pte_pa(e);
    }
    let e = m.load_u64(table.checked_add(index(va, 0) as u64 * 8)?)?;
    Some((table, e))
}

/// Whether the walk for `va` meets a table or a leaf page outside the memory: a broken kernel,
/// which 6.6 refuses and logs, unlike an ordinary fault.
pub(crate) fn outside_memory(m: &GuestView, pgd: u64, va: u64) -> bool {
    if va >> VA_BITS != 0 {
        return false;
    }
    let mut table = pgd;
    for level in (0..=ROOT).rev() {
        let Some(e) = table
            .checked_add(index(va, level) as u64 * 8)
            .and_then(|pa| m.load_u64(pa))
        else {
            return true;
        };
        let leaf = e & (pte::R | pte::W | pte::X) != 0;
        if e & pte::V == 0 || (leaf && level > 0) {
            return false;
        }
        if level == 0 {
            return pte_pa(e).checked_add(PAGE).is_none_or(|end| end > m.len());
        }
        table = pte_pa(e);
    }
    false
}

/// kw_emu.h's rules for a last-level entry, and the shadow's: the page lies wholly inside the
/// memory of `len` bytes.
pub(crate) fn kernel_leaf(len: u64, e: u64) -> Walk {
    let (r, w, x) = (e & pte::R != 0, e & pte::W != 0, e & pte::X != 0);
    let pa = pte_pa(e);
    let vua = pte::V | pte::U | pte::A;
    // R = W = X = 0 would point below the last level; W without R is reserved.
    let ok = e & vua == vua
        && (r || x)
        && !(w && !r)
        && pa.checked_add(PAGE).is_some_and(|end| end <= len);
    if ok {
        Walk::Leaf {
            pa,
            r,
            w,
            x,
            d: e & pte::D != 0,
        }
    } else {
        Walk::Fault
    }
}

/// The shadow leaf descriptor for `w`: its output address with the shadow's rights and attributes.
pub(crate) fn leaf_attr(w: &Walk) -> Option<u64> {
    let Walk::Leaf {
        pa,
        r,
        w: write,
        x,
        d,
    } = *w
    else {
        return None;
    };
    if pa & !desc::OA != 0 || (write && !r) || !(r || x) {
        return None;
    }
    let ap = if write && d {
        desc::AP_EL0_RW
    } else if r {
        desc::AP_EL0_RO
    } else {
        desc::AP_EL1_ONLY
    };
    let xn = if x { 0 } else { desc::UXN };
    Some(pa | ap | xn | desc::LEAF)
}

/// Check mode's judge: true if leaf descriptor `d` grants nothing past `w`, that is it maps
/// `w`'s page with the shadow's attributes and no EL0 right `w` does not allow. It decodes `d`
/// itself, apart from `leaf_attr`, so a wrong translation there cannot pass its own check.
pub(crate) fn judge(d: u64, w: &Walk) -> bool {
    // Stage-1 page descriptor bits: AP[1] gives EL0 access, AP[2] makes it read-only, UXN
    // forbids EL0 exec.
    const VALID: u64 = 1;
    const AP1: u64 = 1 << 6;
    const AP2: u64 = 1 << 7;
    const UXN: u64 = 1 << 54;
    if d & VALID == 0 {
        return true;
    }
    let Walk::Leaf { pa, .. } = *w else {
        return false;
    };
    let read = d & AP1 != 0;
    let write = read && d & AP2 == 0;
    let exec = d & UXN == 0;
    d & desc::OA == pa
        && d & !(desc::OA | AP1 | AP2 | UXN) == desc::LEAF
        && (!read || w.allows(AccessKind::Read))
        && (!write || w.allows(AccessKind::Write))
        && (!exec || w.allows(AccessKind::Exec))
}

/// The result of a fill.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Fill {
    /// A new entry: it needs only the DSB before ERET; `exec` asks for icache maintenance.
    Mapped { exec: bool },
    /// An existing entry changed: TLBI VAE1IS for `va`'s page, and the icache maintenance if
    /// `Shadow::leaf` now executes.
    Upgraded { va: u64 },
    /// The kernel's tables refuse the access: a FAULT event for the kernel.
    Fault(AccessKind),
    /// The pool was re-levelled and nothing else was written: the VM flush runs before any fill.
    Relevelled,
}

/// What `leaf_table` found for a fill.
enum Leaf {
    Table(usize),
    /// It re-levelled the pool and stopped.
    Relevelled,
    /// No page for a table.
    Full,
}

/// The TLB operation a change of the shadow needs before the next ERET.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum TlbOp {
    None,
    /// TLBI VAE1IS for each page (by virtual address).
    Pages(Vec<u64>),
    /// TLBI ASIDE1IS.
    Asid,
    /// TLBI VMALLE1IS: every entry of the VM, global ones too, after the pool re-levels.
    Vm,
}

/// TLB operations owed to the stub, merged as Vm > Asid > Pages.
pub(crate) fn merge(a: TlbOp, b: TlbOp) -> TlbOp {
    match (a, b) {
        (TlbOp::None, x) | (x, TlbOp::None) => x,
        (TlbOp::Vm, _) | (_, TlbOp::Vm) => TlbOp::Vm,
        (TlbOp::Asid, _) | (_, TlbOp::Asid) => TlbOp::Asid,
        (TlbOp::Pages(mut p), TlbOp::Pages(q)) => {
            p.extend(q);
            if p.len() > MAX_TLBI_PAGES {
                TlbOp::Asid
            } else {
                TlbOp::Pages(p)
            }
        }
    }
}

/// What the host writes into the data page for a TLB operation, for the stub to run.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct TlbWords {
    pub vm_flush: u64,
    pub asid_flush: u64,
    pub tlbi_count: u64,
    /// The first `tlbi_count` entries of `tlbi_pages`.
    pub pages: Vec<u64>,
}

/// The data-page words for `op`. A page list longer than MAX_TLBI_PAGES becomes a flush by
/// ASID, as in `merge`, so the words never flush less than `op` asks. No producer queues one
/// today: `clear_range` gives at most TLBI_PAGES or Asid, an upgrade one page, `clear_all` None
/// or Asid, and `merge` turns appended lists longer than MAX_TLBI_PAGES into Asid.
pub(crate) fn tlb_words(op: TlbOp) -> TlbWords {
    let mut w = TlbWords {
        vm_flush: 0,
        asid_flush: 0,
        tlbi_count: 0,
        pages: Vec::new(),
    };
    match op {
        TlbOp::None => {}
        TlbOp::Vm => w.vm_flush = 1,
        TlbOp::Asid => w.asid_flush = 1,
        TlbOp::Pages(p) if p.len() > MAX_TLBI_PAGES => w.asid_flush = 1,
        TlbOp::Pages(p) => {
            w.tlbi_count = p.len() as u64;
            w.pages = p;
        }
    }
    w
}

/// The TLB operation data-page words ask for, as the stub reads them: `vm_flush`, else
/// `asid_flush` or a count above MAX_TLBI_PAGES, else the first `tlbi_count` of `pages`.
pub(crate) fn left_op(vm_flush: u64, asid_flush: u64, tlbi_count: u64, pages: &[u64]) -> TlbOp {
    let n = tlbi_count as usize;
    if vm_flush != 0 {
        TlbOp::Vm
    } else if asid_flush != 0 || n > MAX_TLBI_PAGES {
        TlbOp::Asid
    } else if n == 0 {
        TlbOp::None
    } else {
        TlbOp::Pages(pages[..n].to_vec())
    }
}

/// A shadow leaf that grants more than the kernel's leaf allows now, or maps another page.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Mismatch {
    pub(crate) va: u64,
    /// The shadow's descriptor.
    pub(crate) shadow: u64,
    /// What the kernel's tables give `va`.
    pub(crate) kernel: Walk,
}

/// A leaf a fill wrote (check mode): the page it fills for, its slot, and the PTE it read.
#[derive(Clone, Copy)]
struct Written {
    va: u64,
    page: usize,
    i: usize,
    e: u64,
}

/// What `clear_range` gathers: its pages and the leaves it cleared.
struct Cleared {
    first: u64,
    last: u64,
    pages: Vec<u64>,
    n: usize,
}

/// One vCPU's shadow tree over a pool of 4 KiB table pages; page 0 is the root.
///
/// Pool invariant: a page keeps its table level from its first use until a re-level. A drop
/// returns each page to its level's free list, and an allocation takes from that list before any
/// page with no level yet. So while a queued TLBI ASIDE1IS has not run, a stale descriptor in a
/// walk cache at level k leads only to a page of level k - 1, zeroed or holding what the shadow
/// wrote at that level, and every leaf it reaches is shadow-made (nG = 1, inside the memory), which
/// that TLBI removes. Only a re-level (a level starved while another level has free pages) lets
/// a page change level, and it queues TLBI VMALLE1IS, which removes global entries too.
pub(crate) struct Shadow {
    pool: *mut u8,
    pool_ipa: u64,
    pages: usize,
    /// The first page with no level yet.
    next: usize,
    /// The free and the used table pages of each level below the root.
    free: [Vec<usize>; LEVELS],
    used: [Vec<usize>; LEVELS],
    /// A fill dropped the tree for room: the stub owes a flush by ASID.
    dropped: bool,
    /// A fill re-levelled the pool: the stub owes a flush of the whole VM.
    relevelled: bool,
    /// Neighbours batch fills mapped since the last `take_batched`.
    batched: u64,
    /// Leaves written since the last `check_fills`, when check mode is on.
    fills: Option<Vec<Written>>,
    /// Test knobs: the next fill grants EL0 write; range clears keep this page's leaf.
    #[cfg(any(test, feature = "test-hooks"))]
    pub(crate) widen_next: bool,
    #[cfg(any(test, feature = "test-hooks"))]
    pub(crate) keep: Option<u64>,
}

impl Shadow {
    /// # Safety
    /// `pool..pool + pool_len` must stay valid for reads and writes for the Shadow's life, be
    /// written by nothing else, and be what the hardware sees at IPA `pool_ipa`.
    pub(crate) unsafe fn new(pool: *mut u8, pool_ipa: u64, pool_len: usize) -> Self {
        let pages = pool_len / PAGE as usize;
        assert!(
            pages > ROOT as usize,
            "a shadow pool needs room for one path of tables"
        );
        assert!(
            pool.addr().is_multiple_of(PAGE as usize),
            "the shadow pool must be 4 KiB-aligned"
        );
        assert!(
            pool_ipa.is_multiple_of(PAGE)
                && pool_ipa
                    .checked_add(pool_len as u64)
                    .is_some_and(|end| end <= 1 << VA_BITS),
            "the shadow pool's IPA must be 4 KiB-aligned and below 2^48"
        );
        let s = Shadow {
            pool,
            pool_ipa,
            pages,
            next: 1,
            free: Default::default(),
            used: Default::default(),
            dropped: false,
            relevelled: false,
            batched: 0,
            fills: None,
            #[cfg(any(test, feature = "test-hooks"))]
            widen_next: false,
            #[cfg(any(test, feature = "test-hooks"))]
            keep: None,
        };
        s.zero(0);
        s
    }

    pub(crate) fn root_ipa(&self) -> u64 {
        self.pool_ipa
    }

    /// Maps `va` for `a` if the kernel's tables allow it, with the eligible data leaves around it.
    pub(crate) fn fill(&mut self, m: &GuestView, pgd: u64, va: u64, a: AccessKind) -> Fill {
        let Some((table, e)) = leaf_entry(m, pgd, va) else {
            return Fill::Fault(a);
        };
        let w = kernel_leaf(m.len(), e);
        let Some(want) = leaf_attr(&w).filter(|_| w.allows(a)) else {
            return Fill::Fault(a);
        };
        #[cfg(any(test, feature = "test-hooks"))]
        let want = if std::mem::take(&mut self.widen_next) {
            want & !desc::AP_MASK | desc::AP_EL0_RW
        } else {
            want
        };
        let page = match self.leaf_table(va) {
            Leaf::Table(page) => page,
            Leaf::Relevelled => return Fill::Relevelled,
            Leaf::Full => return Fill::Fault(a),
        };
        let i = index(va, 0);
        let old = self.load(page, i);
        self.store(page, i, want);
        self.note_fill(va, page, i, e);
        self.batched += self.fill_group(m, va, table, page, i);
        if old & desc::VALID != 0 {
            Fill::Upgraded {
                va: va & !(PAGE - 1),
            }
        } else {
            Fill::Mapped {
                exec: want & desc::UXN == 0,
            }
        }
    }

    /// Batch fill: the data leaves of `i`'s aligned group of 64 that kwemu could fill now.
    /// Returns how many it mapped.
    fn fill_group(&mut self, m: &GuestView, va: u64, table: u64, page: usize, i: usize) -> u64 {
        let mut n = 0;
        let first = i & !(BATCH - 1);
        for j in first..first + BATCH {
            if j == i || self.load(page, j) & desc::VALID != 0 {
                continue;
            }
            let Some(e) = table
                .checked_add(j as u64 * 8)
                .and_then(|pa| m.load_u64(pa))
            else {
                continue;
            };
            let w = kernel_leaf(m.len(), e);
            // Exec leaves fill one at a time, each with its cache maintenance.
            if let Walk::Leaf {
                r: true, x: false, ..
            } = w
                && let Some(d) = leaf_attr(&w)
            {
                self.store(page, j, d);
                self.note_fill(va >> 21 << 21 | (j as u64) << PAGE_SHIFT, page, j, e);
                n += 1;
            }
        }
        n
    }

    /// Clears the leaves of the pages `start..end` touches (kw_flush_tlb_range).
    pub(crate) fn clear_range(&mut self, start: u64, end: u64) -> TlbOp {
        if end <= start || start >> VA_BITS != 0 {
            return TlbOp::None;
        }
        let last = (end - 1).min((1 << VA_BITS) - 1);
        let mut c = Cleared {
            first: start >> PAGE_SHIFT,
            last: last >> PAGE_SHIFT,
            pages: Vec::new(),
            n: 0,
        };
        self.clear_in(0, ROOT, 0, &mut c);
        match c.n {
            0 => TlbOp::None,
            n if n > TLBI_PAGES => TlbOp::Asid,
            _ => TlbOp::Pages(c.pages),
        }
    }

    /// Clears `c`'s leaves under table `page` of `level`, whose first page is `vpn`.
    fn clear_in(&self, page: usize, level: u32, vpn: u64, c: &mut Cleared) {
        let shift = 9 * level;
        // The entries that overlap `c.first..=c.last`; the caller passes only an overlapping table.
        let lo = (c.first.max(vpn) - vpn) >> shift;
        let hi = ((c.last - vpn) >> shift).min(ENTRIES as u64 - 1);
        for i in lo as usize..=hi as usize {
            let d = self.load(page, i);
            if d & desc::VALID == 0 {
                continue;
            }
            let v = vpn + ((i as u64) << shift);
            #[cfg(any(test, feature = "test-hooks"))]
            if level == 0 && self.keep == Some(v << PAGE_SHIFT) {
                continue;
            }
            if level == 0 {
                self.store(page, i, 0);
                c.n += 1;
                if c.pages.len() < TLBI_PAGES {
                    c.pages.push(v << PAGE_SHIFT);
                }
            } else if let Some(child) = self.child(d) {
                self.clear_in(child, level - 1, v, c);
            }
        }
    }

    /// Drops the whole tree; its table pages go back to the pool.
    pub(crate) fn clear_all(&mut self) -> TlbOp {
        if self.used.iter().all(Vec::is_empty) {
            return TlbOp::None;
        }
        self.zero(0);
        for (free, used) in self.free.iter_mut().zip(&mut self.used) {
            free.append(used);
        }
        // Walk caches may hold the old table descriptors; their pages keep their levels.
        TlbOp::Asid
    }

    /// The TLB operation fills left by dropping the tree (Asid) or re-levelling the pool (Vm,
    /// which outranks it), once.
    pub(crate) fn take_pending(&mut self) -> TlbOp {
        let op = if self.relevelled {
            TlbOp::Vm
        } else if self.dropped {
            TlbOp::Asid
        } else {
            TlbOp::None
        };
        (self.dropped, self.relevelled) = (false, false);
        op
    }

    /// How many neighbours batch fills mapped since the last call (the stats line).
    pub(crate) fn take_batched(&mut self) -> u64 {
        std::mem::take(&mut self.batched)
    }

    /// The shadow's valid leaf descriptor for `va`, if any.
    pub(crate) fn leaf(&self, va: u64) -> Option<u64> {
        let (page, i) = self.slot_of(va)?;
        Some(self.load(page, i)).filter(|d| d & desc::VALID != 0)
    }

    /// The leaf table and the entry the walk for `va` leads to, if its tables are there.
    fn slot_of(&self, va: u64) -> Option<(usize, usize)> {
        if va >> VA_BITS != 0 {
            return None;
        }
        let mut page = 0;
        for level in (1..=ROOT).rev() {
            page = self.child(self.load(page, index(va, level)))?;
        }
        Some((page, index(va, 0)))
    }

    /// The address whose walk leads to entry `i` of leaf table `page`, if the tree links it.
    fn slot_va(&self, page: usize, i: usize) -> Option<u64> {
        self.table_vpn(0, ROOT, 0, page)
            .map(|vpn| (vpn | i as u64) << PAGE_SHIFT)
    }

    /// The first page of leaf table `target` below table `page` of `level`, whose first is `vpn`.
    fn table_vpn(&self, page: usize, level: u32, vpn: u64, target: usize) -> Option<u64> {
        self.table(page).into_iter().enumerate().find_map(|(j, d)| {
            let vpn = vpn | (j as u64) << (9 * level);
            let child = self.child(d)?;
            if level == 1 {
                (child == target).then_some(vpn)
            } else {
                self.table_vpn(child, level - 1, vpn, target)
            }
        })
    }

    /// Starts keeping, for `check_fills`, each leaf a fill writes with the PTE it was built from.
    pub(crate) fn record_fills(&mut self) {
        self.fills = Some(Vec::new());
    }

    /// Each slot written since the last call whose leaf grants more than the kernel allows
    /// (check mode's fill check): judged against the PTE the fill read, or, for a slot the walk for
    /// the fill's page does not lead to, against the kernel's tables for the page the slot maps.
    pub(crate) fn check_fills(&mut self, m: &GuestView, pgd: u64) -> Vec<Mismatch> {
        let fills = self.fills.as_mut().map(std::mem::take).unwrap_or_default();
        fills
            .into_iter()
            .filter_map(|f| {
                let d = self.load(f.page, f.i);
                let (va, kernel) = if self.slot_of(f.va) == Some((f.page, f.i)) {
                    (f.va, kernel_leaf(m.len(), f.e))
                } else {
                    // A slot no table links grants nothing: the hardware walks from the root.
                    let va = self.slot_va(f.page, f.i)?;
                    (va, walk(m, pgd, va))
                };
                (!judge(d, &kernel)).then_some(Mismatch {
                    va,
                    shadow: d,
                    kernel,
                })
            })
            .collect()
    }

    fn note_fill(&mut self, va: u64, page: usize, i: usize, e: u64) {
        if let Some(f) = &mut self.fills {
            f.push(Written {
                va: va & !(PAGE - 1),
                page,
                i,
                e,
            });
        }
    }

    /// Every shadow leaf that grants more than the kernel's tables allow now (check mode).
    pub(crate) fn compare(&self, m: &GuestView, pgd: u64) -> Vec<Mismatch> {
        let mut out = Vec::new();
        self.compare_in(m, pgd, 0, ROOT, 0, &mut out);
        out
    }

    fn compare_in(
        &self,
        m: &GuestView,
        pgd: u64,
        page: usize,
        level: u32,
        vpn: u64,
        out: &mut Vec<Mismatch>,
    ) {
        for (i, d) in self.table(page).into_iter().enumerate() {
            if d & desc::VALID == 0 {
                continue;
            }
            let vpn = vpn | ((i as u64) << (9 * level));
            let va = vpn << PAGE_SHIFT;
            if level == 0 {
                let kernel = walk(m, pgd, va);
                if !judge(d, &kernel) {
                    out.push(Mismatch {
                        va,
                        shadow: d,
                        kernel,
                    });
                }
                continue;
            }
            match self.child(d) {
                Some(child) if d & !desc::OA == desc::TYPE => {
                    self.compare_in(m, pgd, child, level - 1, vpn, out)
                }
                // Anything else above the last level (a block, stray bits) is not ours.
                _ => out.push(Mismatch {
                    va,
                    shadow: d,
                    kernel: walk(m, pgd, va),
                }),
            }
        }
    }

    /// The leaf table for `va`, made as needed. Short of tables, a fill drops the tree if no
    /// level has a free page, and re-levels the pool (the pool invariant) if another level has;
    /// a re-level writes nothing else, so no word changes level before the VM flush.
    fn leaf_table(&mut self, va: u64) -> Leaf {
        if !self.fits(self.missing(va)) {
            if self.free.iter().all(Vec::is_empty) {
                self.clear_all();
                self.dropped = true;
            }
            if !self.fits(self.missing(va)) {
                self.relevel();
                return Leaf::Relevelled;
            }
        }
        let mut page = 0;
        for level in (1..=ROOT).rev() {
            let i = index(va, level);
            page = match self.child(self.load(page, i)) {
                Some(child) => child,
                None => {
                    let Some(child) = self.alloc(level - 1) else {
                        return Leaf::Full;
                    };
                    self.store(page, i, self.table_desc(child));
                    child
                }
            };
        }
        Leaf::Table(page)
    }

    /// Whether a re-level left the pool waiting for the VM flush (`take_pending` clears it).
    pub(crate) fn relevel_owed(&self) -> bool {
        self.relevelled
    }

    /// Whether a fill of `va` that reaches `leaf_table` re-levels the pool (its choice, unmade).
    pub(crate) fn would_relevel(&self, va: u64) -> bool {
        if self.fits(self.missing(va)) {
            return false;
        }
        if !self.free.iter().all(Vec::is_empty) {
            return true;
        }
        // Dropping the tree frees each used page at its level, and `va` then lacks every table.
        let fresh = self.used.iter().filter(|u| u.is_empty()).count();
        fresh > self.pages - self.next
    }

    /// How many tables `va` lacks on its way to a leaf table.
    fn missing(&self, va: u64) -> usize {
        let mut page = 0;
        for level in (1..=ROOT).rev() {
            match self.child(self.load(page, index(va, level))) {
                Some(child) => page = child,
                None => return level as usize,
            }
        }
        0
    }

    /// Whether the pool has one table for each of the `n` lowest levels.
    fn fits(&self, n: usize) -> bool {
        let fresh = self.free.iter().take(n).filter(|f| f.is_empty()).count();
        fresh <= self.pages - self.next
    }

    /// Drops the tree and frees every page for any level; the stub then flushes the whole VM.
    fn relevel(&mut self) {
        self.zero(0);
        for list in self.free.iter_mut().chain(&mut self.used) {
            list.clear();
        }
        self.next = 1;
        self.relevelled = true;
    }

    /// A zeroed table page of `level`: a free one of that level, else one with no level yet.
    fn alloc(&mut self, level: u32) -> Option<usize> {
        let l = level as usize;
        let page = match self.free.get_mut(l)?.pop() {
            Some(page) => page,
            None if self.next < self.pages => {
                self.next += 1;
                self.next - 1
            }
            None => return None,
        };
        self.used.get_mut(l)?.push(page);
        self.zero(page);
        // The zeros must be visible to every walk before a store links the page.
        #[cfg(target_arch = "aarch64")]
        // SAFETY: a barrier only; no `nomem`, so the compiler keeps earlier stores before it.
        unsafe {
            core::arch::asm!("dsb ishst", options(nostack, preserves_flags));
        }
        Some(page)
    }

    /// The table page a descriptor links, if it is a table descriptor into this pool.
    fn child(&self, d: u64) -> Option<usize> {
        if d & desc::TYPE != desc::TYPE {
            return None;
        }
        let off = (d & desc::OA).checked_sub(self.pool_ipa)?;
        let page = usize::try_from(off / PAGE).ok()?;
        (page != 0 && page < self.pages).then_some(page)
    }

    fn table_desc(&self, page: usize) -> u64 {
        (self.pool_ipa + page as u64 * PAGE) | desc::TYPE
    }

    /// Entry `i` of table page `page`.
    fn slot(&self, page: usize, i: usize) -> &AtomicU64 {
        assert!(
            page < self.pages && i < ENTRIES,
            "a shadow slot outside the pool"
        );
        let p = self
            .pool
            .wrapping_add(page * PAGE as usize + i * 8)
            .cast::<u64>();
        // SAFETY: an aligned word inside the pool (asserted), which `new`'s caller keeps valid;
        // only this Shadow writes it, and the hardware walker only reads it.
        unsafe { AtomicU64::from_ptr(p) }
    }

    fn load(&self, page: usize, i: usize) -> u64 {
        self.slot(page, i).load(Ordering::Relaxed)
    }

    /// One 64-bit store; walks see it only after a DSB on this core (see `alloc`).
    fn store(&self, page: usize, i: usize, v: u64) {
        self.slot(page, i).store(v, Ordering::Release);
    }

    fn zero(&self, page: usize) {
        for i in 0..ENTRIES {
            self.store(page, i, 0);
        }
    }

    /// A copy of table page `page`, for a scan of the whole tree.
    fn table(&self, page: usize) -> [u64; ENTRIES] {
        assert!(page < self.pages, "a shadow table outside the pool");
        let mut t = [0; ENTRIES];
        let p = self.pool.wrapping_add(page * PAGE as usize).cast::<u64>();
        // SAFETY: a whole page inside the pool (asserted); the Shadow is !Sync, so no other thread
        // writes it meanwhile, and the hardware only reads it.
        unsafe { ptr::copy_nonoverlapping(p, t.as_mut_ptr(), ENTRIES) };
        t
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::contract::AccessKind::{Exec, Read, Write};

    // Sv48 PTE bits as kw_emu.h:24-33 lists them.
    const V: u64 = 1 << 0;
    const R: u64 = 1 << 1;
    const W: u64 = 1 << 2;
    const X: u64 = 1 << 3;
    const U: u64 = 1 << 4;
    const G: u64 = 1 << 5;
    const A: u64 = 1 << 6;
    const D: u64 = 1 << 7;
    const PPN44: u64 = (1 << 44) - 1;

    // arm64 stage-1 descriptor fields, written out here rather than taken from the module.
    const AP: u64 = 0b11 << 6;
    const AP_EL0_RO: u64 = 0b11 << 6;
    const AP_EL0_RW: u64 = 0b01 << 6;
    const AP_EL1_ONLY: u64 = 0;
    const UXN: u64 = 1 << 54;
    const NG: u64 = 1 << 11;
    const OA: u64 = 0x0000_ffff_ffff_f000;
    /// Page type, inner shareable, AF, nG, PXN, AttrIndx 0.
    const LEAF_BITS: u64 = 0b11 | (0b11 << 8) | (1 << 10) | (1 << 11) | (1 << 53);

    const P: u64 = 4096;
    const MEM_PAGES: u64 = 64;
    const LEN: u64 = MEM_PAGES * P;
    const POOL_IPA: u64 = 0x1_0010_0000;
    const POOL_LEN: usize = 1 << 20;
    /// A 2 MiB-aligned region plus one group of 64, so the group before it shares its leaf table.
    const GROUP: u64 = 0x7f12_3440_0000 + 64 * P;

    /// Guest memory in a `Vec<u8>`: a 4 KiB-aligned window of `cap` bytes, tables from page 1 up.
    struct Mem {
        _buf: Vec<u8>,
        base: *mut u8,
        cap: u64,
        next: u64,
    }

    impl Mem {
        fn new(cap: u64) -> Mem {
            let mut buf = vec![0u8; (cap + P) as usize];
            let p = buf.as_mut_ptr();
            let base = p.wrapping_add(p.align_offset(P as usize));
            Mem {
                _buf: buf,
                base,
                cap,
                next: P,
            }
        }

        /// A view of the first `len` bytes; the rest of the window is host memory past its end.
        fn view(&self, len: u64) -> GuestView {
            assert!(len <= self.cap);
            // SAFETY: the window lives in `_buf` for as long as the test keeps `self`.
            unsafe { GuestView::new(self.base, len) }
        }

        fn get(&self, pa: u64) -> u64 {
            assert!(pa.is_multiple_of(8) && pa + 8 <= self.cap);
            // SAFETY: an aligned word inside the window.
            u64::from_le(unsafe { self.base.add(pa as usize).cast::<u64>().read() })
        }

        fn set(&mut self, pa: u64, v: u64) {
            assert!(pa.is_multiple_of(8) && pa + 8 <= self.cap);
            // SAFETY: an aligned word inside the window.
            unsafe { self.base.add(pa as usize).cast::<u64>().write(v.to_le()) }
        }

        fn zero_page(&mut self, pa: u64) {
            assert!(pa.is_multiple_of(P) && pa + P <= self.cap);
            // SAFETY: a whole page inside the window.
            unsafe { self.base.add(pa as usize).write_bytes(0, P as usize) }
        }

        fn table(&mut self) -> u64 {
            let t = self.next;
            self.next += P;
            assert!(
                self.next <= self.cap / 2,
                "test tables run into the data pages"
            );
            t
        }

        /// The address of `va`'s leaf entry below `pgd`, making the missing tables.
        fn slot(&mut self, pgd: u64, va: u64) -> u64 {
            let mut t = pgd;
            for level in (1..=3).rev() {
                let a = t + idx(va, level) * 8;
                let e = self.get(a);
                t = if e & V != 0 {
                    ((e >> 10) & PPN44) << 12
                } else {
                    let n = self.table();
                    self.set(a, pte(n, 0));
                    n
                };
            }
            t + idx(va, 0) * 8
        }

        fn map(&mut self, pgd: u64, va: u64, e: u64) {
            let s = self.slot(pgd, va);
            self.set(s, e);
        }
    }

    fn idx(va: u64, level: u32) -> u64 {
        (va >> (12 + 9 * level)) & 511
    }

    /// A valid PTE for `pa` with `flags`.
    fn pte(pa: u64, flags: u64) -> u64 {
        ((pa >> 12) << 10) | flags | V
    }

    /// Data page `k`, in the upper half of the test memory.
    fn data(k: u64) -> u64 {
        (MEM_PAGES / 2 + k) * P
    }

    /// A table pool in a `Vec<u8>`, 4 KiB-aligned.
    struct Pool {
        _buf: Vec<u8>,
        base: *mut u8,
        len: usize,
    }

    impl Pool {
        fn new(len: usize) -> Pool {
            let mut buf = vec![0u8; len + P as usize];
            let p = buf.as_mut_ptr();
            let base = p.wrapping_add(p.align_offset(P as usize));
            Pool {
                _buf: buf,
                base,
                len,
            }
        }

        fn shadow(&self) -> Shadow {
            // SAFETY: the pool lives in `_buf` for as long as the test keeps `self`, and only this
            // Shadow writes it.
            unsafe { Shadow::new(self.base, POOL_IPA, self.len) }
        }

        /// Entry `i` of the pool table at `ipa`, or None if that table is not in the pool.
        fn entry(&self, ipa: u64, i: u64) -> Option<u64> {
            assert!(i < 512);
            let off = ipa.checked_sub(POOL_IPA)?;
            if !off.is_multiple_of(P) || off + P > self.len as u64 {
                return None;
            }
            // SAFETY: inside the pool (checked above); the Shadow is idle meanwhile.
            Some(unsafe { self.base.add((off + i * 8) as usize).cast::<u64>().read() })
        }

        /// Every word of the pool.
        fn words(&self) -> Vec<u64> {
            (0..self.len as u64 / 8)
                .map(|k| {
                    let (ipa, i) = (POOL_IPA + k / 512 * P, k % 512);
                    self.entry(ipa, i).expect("inside the pool")
                })
                .collect()
        }

        fn set_entry(&self, ipa: u64, i: u64, v: u64) {
            assert!(self.entry(ipa, i).is_some());
            let off = ipa - POOL_IPA;
            // SAFETY: inside the pool (asserted above); the Shadow is idle meanwhile.
            unsafe { self.base.add((off + i * 8) as usize).cast::<u64>().write(v) }
        }

        /// Every table page of the tree as (IPA, level), the root included.
        fn tables(&self, root_ipa: u64) -> Vec<(u64, u32)> {
            let mut out = vec![(root_ipa, 3u32)];
            let mut k = 0;
            while let Some(&(ipa, level)) = out.get(k) {
                k += 1;
                for i in (0..512).filter(|_| level > 0) {
                    let d = self.entry(ipa, i).expect("a table outside the pool");
                    if d & 1 != 0 {
                        out.push((d & OA, level - 1));
                    }
                }
            }
            out
        }

        /// What a walker reaches from the table at `ipa` read as `level` (a stale walk cache's
        /// view) that the shadow would not make for a memory of `len` bytes.
        fn reach(&self, ipa: u64, level: u32, len: u64, bad: &mut Vec<String>) {
            for i in 0..512 {
                let Some(d) = self.entry(ipa, i) else {
                    bad.push(format!(
                        "a level {level} table at 0x{ipa:x}, outside the pool"
                    ));
                    return;
                };
                if d & 1 == 0 {
                    continue;
                }
                if level == 0 {
                    if d & !(AP | UXN | OA) != LEAF_BITS || (d & OA) + P > len {
                        bad.push(format!("leaf 0x{d:x} in 0x{ipa:x}"));
                    }
                } else if d & 0b11 != 0b11 {
                    bad.push(format!("block 0x{d:x} at level {level}"));
                } else {
                    self.reach(d & OA, level - 1, len, bad);
                }
            }
        }

        /// Every valid leaf as (va, descriptor), read from the pool by IPA without `Shadow`'s code.
        fn leaves(&self, root_ipa: u64) -> Vec<(u64, u64)> {
            let mut out = Vec::new();
            let mut todo = vec![(root_ipa, 3u32, 0u64)];
            while let Some((ipa, level, va)) = todo.pop() {
                let off = ipa.checked_sub(POOL_IPA).expect("a table below the pool");
                assert!(
                    off.is_multiple_of(P) && off + P <= self.len as u64,
                    "table 0x{ipa:x} outside the pool"
                );
                for i in 0..512u64 {
                    // SAFETY: inside the pool (asserted above); the Shadow is idle meanwhile.
                    let d = unsafe { self.base.add((off + i * 8) as usize).cast::<u64>().read() };
                    if d & 1 == 0 {
                        continue;
                    }
                    let va = va | (i << (12 + 9 * level));
                    if level == 0 {
                        out.push((va, d));
                    } else {
                        assert_eq!(d & !OA, 0b11, "not a table descriptor at level {level}");
                        todo.push((d & OA, level - 1, va));
                    }
                }
            }
            out
        }
    }

    /// A walker written from kw_emu.h:20-35 alone, over the memory's bytes: the
    /// physical page `va` reaches for `a`, or None.
    fn reference(mem: &Mem, len: u64, pgd: u64, va: u64, a: AccessKind) -> Option<u64> {
        // "user virtual addresses below 2^48".
        if va >= 1 << 48 {
            return None;
        }
        let word = |pa: u64| -> Option<u64> {
            if !pa.is_multiple_of(8) || pa.checked_add(8)? > len {
                return None;
            }
            Some(mem.get(pa))
        };
        let mut table = pgd;
        for shift in [39u32, 30, 21, 12] {
            let e = word(table.checked_add(((va >> shift) & 0x1ff) * 8)?)?;
            if e & V == 0 {
                return None;
            }
            // "bits 10..53 PPN (physical address >> 12)".
            let pa = ((e >> 10) & ((1u64 << 44) - 1)) << 12;
            if e & (R | W | X) == 0 {
                // "A valid PTE with R=W=X=0 points to the next level."
                if shift == 12 {
                    return None;
                }
                table = pa;
                continue;
            }
            // "Leaves are only honoured at the last level (no huge pages)."
            if shift != 12 {
                return None;
            }
            let need = match a {
                Read => R | U | A,
                Write => W | U | A | D,
                Exec => X | U | A,
            };
            // kw_emu.h: the access's bits, and W without R is reserved.
            if e & need != need || e & (R | W) == W {
                return None;
            }
            // 6.6: a page not wholly inside the memory is never mapped.
            return (pa + P <= len).then_some(pa);
        }
        None
    }

    fn setup() -> (Mem, u64, Pool) {
        let mut mem = Mem::new(LEN);
        let pgd = mem.table();
        (mem, pgd, Pool::new(POOL_LEN))
    }

    /// AP and "executes" of a leaf.
    fn rights(d: Option<u64>) -> Option<(u64, bool)> {
        d.map(|d| (d & AP, d & UXN == 0))
    }

    /// The kernel's leaf for page `pa` with R, W, X and D.
    fn kleaf(pa: u64, r: bool, w: bool, x: bool, d: bool) -> Walk {
        Walk::Leaf { pa, r, w, x, d }
    }

    #[test]
    fn read_needs_r_u_a() {
        let (mut mem, pgd, pool) = setup();
        let m = mem.view(LEN);
        let mut s = pool.shadow();
        let cases = [
            (R | U | A, true),
            (X | U | A, false),
            (R | A, false),
            (R | U, false),
        ];
        for (k, (flags, ok)) in cases.into_iter().enumerate() {
            let va = GROUP + k as u64 * 64 * P;
            mem.map(pgd, va, pte(data(k as u64), flags));
            let want = if ok {
                Fill::Mapped { exec: false }
            } else {
                Fill::Fault(Read)
            };
            assert_eq!(s.fill(&m, pgd, va, Read), want, "flags 0x{flags:x}");
            assert_eq!(walk(&m, pgd, va).allows(Read), ok);
            assert_eq!(s.leaf(va).is_some(), ok);
        }
        assert!(s.compare(&m, pgd).is_empty());
    }

    #[test]
    fn write_needs_d() {
        let (mut mem, pgd, pool) = setup();
        let m = mem.view(LEN);
        let mut s = pool.shadow();
        let (rw, clean, ro) = (GROUP, GROUP + 64 * P, GROUP + 128 * P);
        mem.map(pgd, rw, pte(data(0), R | W | U | A | D));
        mem.map(pgd, clean, pte(data(1), R | W | U | A));
        mem.map(pgd, ro, pte(data(2), R | U | A | D));
        assert_eq!(s.fill(&m, pgd, rw, Write), Fill::Mapped { exec: false });
        assert_eq!(rights(s.leaf(rw)), Some((AP_EL0_RW, false)));
        assert_eq!(s.fill(&m, pgd, clean, Write), Fill::Fault(Write));
        assert_eq!(s.leaf(clean), None);
        assert_eq!(s.fill(&m, pgd, clean, Read), Fill::Mapped { exec: false });
        assert_eq!(
            rights(s.leaf(clean)),
            Some((AP_EL0_RO, false)),
            "D clear maps read-only"
        );
        assert_eq!(s.fill(&m, pgd, ro, Write), Fill::Fault(Write));
        assert!(s.compare(&m, pgd).is_empty());
    }

    #[test]
    fn exec_needs_x_u_a() {
        let (mut mem, pgd, pool) = setup();
        let m = mem.view(LEN);
        let mut s = pool.shadow();
        let cases = [
            (X | U | A, true),
            (R | X | U | A, true),
            (R | U | A, false),
            (X | A, false),
            (X | U, false),
        ];
        for (k, (flags, ok)) in cases.into_iter().enumerate() {
            let va = GROUP + k as u64 * 64 * P;
            mem.map(pgd, va, pte(data(k as u64), flags));
            let want = if ok {
                Fill::Mapped { exec: true }
            } else {
                Fill::Fault(Exec)
            };
            assert_eq!(s.fill(&m, pgd, va, Exec), want, "flags 0x{flags:x}");
            assert_eq!(walk(&m, pgd, va).allows(Exec), ok);
        }
        assert!(s.compare(&m, pgd).is_empty());
    }

    #[test]
    fn w_without_r_is_reserved() {
        let (mut mem, pgd, pool) = setup();
        let m = mem.view(LEN);
        let mut s = pool.shadow();
        for (k, flags) in [W | U | A | D, W | X | U | A | D].into_iter().enumerate() {
            let va = GROUP + k as u64 * 64 * P;
            mem.map(pgd, va, pte(data(k as u64), flags));
            assert_eq!(walk(&m, pgd, va), Walk::Fault, "flags 0x{flags:x}");
            for a in [Read, Write, Exec] {
                assert_eq!(s.fill(&m, pgd, va, a), Fill::Fault(a), "flags 0x{flags:x}");
            }
            assert_eq!(s.leaf(va), None);
        }
    }

    #[test]
    fn leaf_above_the_last_level_faults() {
        let (mut mem, pgd, pool) = setup();
        let m = mem.view(LEN);
        let mut s = pool.shadow();
        let all = R | W | X | U | A | D;
        for level in 1..=3u32 {
            let va = u64::from(level) << 39;
            let slot = mem.slot(pgd, va);
            mem.set(slot, pte(data(u64::from(level)), all));
            assert!(walk(&m, pgd, va).allows(Read), "the whole path maps");
            // Mark level `level`'s entry a leaf; its PPN still points to the next table.
            let mut t = pgd;
            for l in (level + 1..=3).rev() {
                t = ((mem.get(t + idx(va, l) * 8) >> 10) & PPN44) << 12;
            }
            let at = t + idx(va, level) * 8;
            mem.set(at, mem.get(at) | all);
            assert_eq!(walk(&m, pgd, va), Walk::Fault, "a leaf at level {level}");
            for a in [Read, Write, Exec] {
                assert_eq!(
                    s.fill(&m, pgd, va, a),
                    Fill::Fault(a),
                    "a leaf at level {level}"
                );
            }
        }
        // A pointer (R = W = X = 0) at the last level.
        let va = 4 << 39;
        mem.map(pgd, va, pte(data(4), U | A | D));
        assert_eq!(walk(&m, pgd, va), Walk::Fault);
        assert_eq!(s.fill(&m, pgd, va, Read), Fill::Fault(Read));
        assert!(pool.leaves(s.root_ipa()).is_empty());
    }

    #[test]
    fn va_at_2_pow_48_faults() {
        let (mut mem, pgd, pool) = setup();
        let m = mem.view(LEN);
        let mut s = pool.shadow();
        let top = (1 << 48) - P;
        mem.map(pgd, 0, pte(data(0), R | U | A));
        mem.map(pgd, top, pte(data(1), R | U | A));
        assert_eq!(s.fill(&m, pgd, top, Read), Fill::Mapped { exec: false });
        // 2^48 has the index bits of va 0, which is mapped: only the range check refuses it.
        for va in [1 << 48, (1 << 48) + P, top | 1 << 63, u64::MAX] {
            assert_eq!(walk(&m, pgd, va), Walk::Fault, "va 0x{va:x}");
            assert_eq!(s.fill(&m, pgd, va, Read), Fill::Fault(Read), "va 0x{va:x}");
            assert_eq!(s.leaf(va), None);
        }
        assert_eq!(s.leaf(0), None);
        assert_eq!(s.clear_range(1 << 48, u64::MAX), TlbOp::None);
    }

    #[test]
    fn ppn_outside_memory_is_refused() {
        let (mut mem, pgd, pool) = setup();
        let mut s = pool.shadow();
        let last = LEN - P;
        let cases = [
            (last, true),
            (LEN, false),
            (LEN + P, false),
            (PPN44 << 12, false),
        ];
        for (k, (pa, ok)) in cases.into_iter().enumerate() {
            let va = GROUP + k as u64 * 64 * P;
            mem.map(pgd, va, pte(pa, R | W | U | A | D));
            let m = mem.view(LEN);
            let want = if ok {
                Fill::Mapped { exec: false }
            } else {
                Fill::Fault(Read)
            };
            assert_eq!(s.fill(&m, pgd, va, Read), want, "pa 0x{pa:x}");
            assert_eq!(outside_memory(&m, pgd, va), !ok, "pa 0x{pa:x}");
        }
        // A page that starts inside but ends past a memory that is not a whole number of pages.
        let m = mem.view(LEN - 8);
        s.clear_all();
        assert_eq!(walk(&m, pgd, GROUP), Walk::Fault);
        assert_eq!(s.fill(&m, pgd, GROUP, Read), Fill::Fault(Read));
        for (va, d) in pool.leaves(s.root_ipa()) {
            assert!((d & OA) + P <= LEN - 8, "va 0x{va:x} maps 0x{d:x}");
        }
    }

    #[test]
    fn table_outside_memory_is_refused() {
        let mut mem = Mem::new(LEN);
        let pool = Pool::new(POOL_LEN);
        let mut s = pool.shadow();
        let len = LEN / 2;
        let m = mem.view(len);
        let va = GROUP;
        // Valid trees with one table past `len`, in host memory the view must not read: each tree
        // has four pages, inside from page 4 up or outside from `len` up.
        for (k, out) in [3u32, 2, 1, 0].into_iter().enumerate() {
            let k = k as u64;
            let page = |l: u32| {
                let n = 4 * k + u64::from(l);
                if l == out { len + n * P } else { 4 * P + n * P }
            };
            for l in (0..=3u32).rev() {
                let e = if l == 0 {
                    pte(P, R | U | A)
                } else {
                    pte(page(l - 1), 0)
                };
                mem.set(page(l) + idx(va, l) * 8, e);
            }
            let pgd = page(3);
            assert_eq!(
                walk(&m, pgd, va),
                Walk::Fault,
                "table of level {out} outside"
            );
            assert_eq!(s.fill(&m, pgd, va, Read), Fill::Fault(Read));
            assert!(outside_memory(&m, pgd, va), "table of level {out} outside");
            // The same tree with all of the memory in view maps.
            assert!(
                walk(&mem.view(LEN), pgd, va).allows(Read),
                "level {out} inside"
            );
        }
        // A table pointer far past the memory.
        let pgd = 20 * P;
        mem.set(pgd + idx(va, 3) * 8, pte(PPN44 << 12, 0));
        assert_eq!(walk(&m, pgd, va), Walk::Fault);
        assert_eq!(walk(&m, !(P - 1), va), Walk::Fault, "pgd far outside");
        assert!(outside_memory(&m, pgd, va));
        assert!(outside_memory(&m, !(P - 1), va));
        assert!(pool.leaves(s.root_ipa()).is_empty());
    }

    #[test]
    fn ordinary_faults_are_not_outside_memory() {
        let (mut mem, pgd, _pool) = setup();
        let m = mem.view(LEN);
        let va = GROUP;
        assert!(!outside_memory(&m, pgd, va), "no tables yet");
        for flags in [
            R | U,
            R | A,
            W | U | A,
            (R | U | A) & !V,
            R | U | A,
            X | U | A,
        ] {
            let e = if flags & V == 0 {
                ((data(0) >> 12) << 10) | flags
            } else {
                pte(data(0), flags)
            };
            mem.map(pgd, va, e);
            assert!(!outside_memory(&m, pgd, va), "flags 0x{flags:x}");
        }
        assert!(!outside_memory(&m, pgd, 1 << 48), "past the user range");
        // A leaf above the last level is refused by its kind, not its address.
        let top = pgd + idx(va, 3) * 8;
        mem.set(top, pte(LEN, R | U | A));
        assert!(!outside_memory(&m, pgd, va));
    }

    #[test]
    fn rights_match_the_6_6_table() {
        let pa = 0x5000;
        let leaf = |r, w, x, d| leaf_attr(&Walk::Leaf { pa, r, w, x, d });
        // R: EL0 read-only, no exec.
        assert_eq!(
            rights(leaf(true, false, false, false)),
            Some((AP_EL0_RO, false))
        );
        // R W, D = 1: EL0 read-write, no exec.
        assert_eq!(
            rights(leaf(true, true, false, true)),
            Some((AP_EL0_RW, false))
        );
        // R W, D = 0: EL0 read-only, no exec.
        assert_eq!(
            rights(leaf(true, true, false, false)),
            Some((AP_EL0_RO, false))
        );
        // X only: no EL0 data access, exec.
        assert_eq!(
            rights(leaf(false, false, true, false)),
            Some((AP_EL1_ONLY, true))
        );
        // R X: as R, exec.
        assert_eq!(
            rights(leaf(true, false, true, false)),
            Some((AP_EL0_RO, true))
        );
        // R W X: as R W, exec.
        assert_eq!(
            rights(leaf(true, true, true, true)),
            Some((AP_EL0_RW, true))
        );
        assert_eq!(
            rights(leaf(true, true, true, false)),
            Some((AP_EL0_RO, true))
        );
        // V, U or A clear; W without R; a leaf above the last level; va >= 2^48: no entry.
        assert_eq!(leaf_attr(&Walk::Fault), None);
        assert_eq!(leaf(false, true, false, true), None, "W without R");
        // Every leaf: the page, AF, nG, PXN, inner shareable, normal memory (AttrIndx 0).
        for (r, w, x, d) in [
            (true, false, false, false),
            (true, true, true, true),
            (false, false, true, false),
        ] {
            let desc = leaf(r, w, x, d).unwrap();
            assert_eq!(desc & !(AP | UXN), pa | LEAF_BITS, "0x{desc:x}");
        }
    }

    #[test]
    fn batch_fill_maps_only_eligible_neighbours() {
        let (mut mem, pgd, pool) = setup();
        let m = mem.view(LEN);
        let mut s = pool.shadow();
        let at = |k: i64| GROUP.wrapping_add_signed(k * P as i64);
        let cases = [
            (0, data(0), R | U | A, Some((AP_EL0_RO, false))),
            (1, data(1), R | W | U | A | D, Some((AP_EL0_RW, false))),
            (2, data(2), R | W | U | A, Some((AP_EL0_RO, false))),
            (3, data(3), R | U, None),
            (4, data(4), R | A, None),
            (5, data(5), R | W | U | A | D, Some((AP_EL0_RW, false))),
            (6, data(6), R | X | U | A, None),
            (7, data(7), X | U | A, None),
            (8, data(8), W | U | A | D, None),
            (9, LEN, R | U | A, None),
            (10, data(10), (R | U | A) & !V, None),
            (63, data(11), R | U | A | G, Some((AP_EL0_RO, false))),
            (64, data(12), R | U | A, None),
            (-1, data(13), R | U | A, None),
        ];
        for (k, pa, flags, _) in cases {
            // Entry 10 has V clear.
            let e = if k == 10 {
                ((pa >> 12) << 10) | flags
            } else {
                pte(pa, flags)
            };
            mem.map(pgd, at(k), e);
        }
        assert_eq!(s.fill(&m, pgd, at(5), Read), Fill::Mapped { exec: false });
        for (k, _, flags, want) in cases {
            assert_eq!(rights(s.leaf(at(k))), want, "entry {k}, flags 0x{flags:x}");
        }
        assert_eq!(pool.leaves(s.root_ipa()).len(), 5);
        assert_eq!(s.take_batched(), 4, "the neighbours, once");
        assert_eq!(s.take_batched(), 0);
        assert!(s.compare(&m, pgd).is_empty());
        // The exec neighbours fill one at a time, each its own exec fill.
        assert_eq!(s.fill(&m, pgd, at(6), Read), Fill::Mapped { exec: true });
        assert_eq!(s.fill(&m, pgd, at(7), Exec), Fill::Mapped { exec: true });
        assert_eq!(pool.leaves(s.root_ipa()).len(), 7);
    }

    #[test]
    fn a_permission_fault_after_d_set_upgrades() {
        let (mut mem, pgd, pool) = setup();
        let m = mem.view(LEN);
        let mut s = pool.shadow();
        let va = GROUP + 3 * P;
        let slot = mem.slot(pgd, va);
        mem.set(slot, pte(data(0), R | W | U | A));
        assert_eq!(s.fill(&m, pgd, va, Read), Fill::Mapped { exec: false });
        assert_eq!(rights(s.leaf(va)), Some((AP_EL0_RO, false)));
        assert_eq!(s.fill(&m, pgd, va + 8, Write), Fill::Fault(Write));
        // Another CPU's fault path sets D and flushes only there.
        mem.set(slot, pte(data(0), R | W | U | A | D));
        assert_eq!(s.fill(&m, pgd, va + 8, Write), Fill::Upgraded { va });
        assert_eq!(rights(s.leaf(va)), Some((AP_EL0_RW, false)));
        assert_eq!(s.leaf(va).map(|d| d & OA), Some(data(0)));
        assert!(s.compare(&m, pgd).is_empty());
    }

    #[test]
    fn flush_of_33_pages_is_an_asid_flush() {
        let (mut mem, pgd, pool) = setup();
        let m = mem.view(LEN);
        let mut s = pool.shadow();
        for k in 0..33 {
            mem.map(pgd, GROUP + k * P, pte(data(k % 16), R | U | A));
        }
        assert_eq!(
            s.clear_range(GROUP, GROUP + 33 * P),
            TlbOp::None,
            "nothing mapped yet"
        );
        assert_eq!(s.fill(&m, pgd, GROUP, Read), Fill::Mapped { exec: false });
        assert_eq!(pool.leaves(s.root_ipa()).len(), 33, "one batch fill");
        assert_eq!(s.clear_range(GROUP, GROUP + 33 * P), TlbOp::Asid);
        assert!(pool.leaves(s.root_ipa()).is_empty());
        assert_eq!(s.fill(&m, pgd, GROUP, Read), Fill::Mapped { exec: false });
        let pages = (0..32).map(|k| GROUP + k * P).collect();
        assert_eq!(s.clear_range(GROUP, GROUP + 32 * P), TlbOp::Pages(pages));
        assert_eq!(
            pool.leaves(s.root_ipa()),
            vec![(GROUP + 32 * P, s.leaf(GROUP + 32 * P).unwrap())]
        );
        // A range touches every page it overlaps; end is exclusive.
        assert_eq!(
            s.clear_range(GROUP + 32 * P - 1, GROUP + 32 * P),
            TlbOp::None
        );
        assert_eq!(
            s.clear_range(GROUP + 32 * P + 1, GROUP + 32 * P + 2),
            TlbOp::Pages(vec![GROUP + 32 * P])
        );
        // The whole address space, with one leaf mapped.
        assert_eq!(
            s.fill(&m, pgd, GROUP + 7 * P, Read),
            Fill::Mapped { exec: false }
        );
        s.clear_range(GROUP, GROUP + 7 * P);
        s.clear_range(GROUP + 8 * P, GROUP + 64 * P);
        assert_eq!(
            s.clear_range(0, u64::MAX),
            TlbOp::Pages(vec![GROUP + 7 * P])
        );
        assert_eq!(s.clear_range(5, 5), TlbOp::None);
    }

    #[test]
    fn a_page_list_past_the_stub_limit_becomes_an_asid_flush() {
        let words = |n: u64| tlb_words(TlbOp::Pages((0..n).map(|k| GROUP + k * P).collect()));
        let at_limit = words(MAX_TLBI_PAGES as u64);
        assert_eq!(
            (at_limit.asid_flush, at_limit.tlbi_count),
            (0, MAX_TLBI_PAGES as u64)
        );
        let past = words(MAX_TLBI_PAGES as u64 + 1);
        assert_eq!((past.vm_flush, past.asid_flush, past.tlbi_count), (0, 1, 0));
        assert!(past.pages.is_empty());
    }

    #[test]
    fn pool_exhaustion_drops_the_tree() {
        let (mut mem, pgd, _) = setup();
        let m = mem.view(LEN);
        // 16 pages: the root and 15, three for each leaf in its own root entry.
        let pool = Pool::new(64 << 10);
        let mut s = pool.shadow();
        let va = |k: u64| (k << 39) + k * P;
        for k in 0..6 {
            mem.map(pgd, va(k), pte(data(k), R | U | A));
        }
        for k in 0..5 {
            assert_eq!(s.fill(&m, pgd, va(k), Read), Fill::Mapped { exec: false });
            assert_eq!(s.take_pending(), TlbOp::None);
        }
        assert_eq!(pool.leaves(s.root_ipa()).len(), 5);
        assert_eq!(s.fill(&m, pgd, va(5), Read), Fill::Mapped { exec: false });
        assert_eq!(
            s.take_pending(),
            TlbOp::Asid,
            "the drop asks for a flush by ASID"
        );
        assert_eq!(s.take_pending(), TlbOp::None);
        // Only the new leaf: the reused table pages came back zeroed.
        assert_eq!(
            pool.leaves(s.root_ipa()),
            vec![(va(5), s.leaf(va(5)).unwrap())]
        );
        for k in 0..5 {
            assert_eq!(s.leaf(va(k)), None);
        }
        assert!(s.compare(&m, pgd).is_empty());
        assert_eq!(s.clear_all(), TlbOp::Asid);
        assert_eq!(s.clear_all(), TlbOp::None);
        assert!(pool.leaves(s.root_ipa()).is_empty());
    }

    #[test]
    fn stale_table_descriptors_reach_only_shadow_made_leaves() {
        let (mut mem, pgd, _) = setup();
        let m = mem.view(LEN);
        let pool = Pool::new(16 * P as usize);
        let mut s = pool.shadow();
        // One root entry over three regions: tables of levels 2, 1, 0, 1, 0 and 0.
        let old = [1 << 39, (1 << 39) + (1 << 30), (1 << 39) + (1 << 21)];
        // Three root entries, each wanting a table at every level.
        let new = [2 << 39, 3 << 39, 4 << 39];
        for (k, va) in old.into_iter().chain(new).enumerate() {
            mem.map(pgd, va, pte(data(k as u64), R | U | A));
        }
        for va in old {
            assert_eq!(s.fill(&m, pgd, va, Read), Fill::Mapped { exec: false });
        }
        // Each old table descriptor, as the table it points to and the level it was read at.
        let stale: Vec<(u64, u32)> = pool.tables(s.root_ipa()).into_iter().skip(1).collect();
        assert_eq!(stale.len(), 6);
        assert_eq!(s.clear_all(), TlbOp::Asid);
        for va in new {
            assert_eq!(s.fill(&m, pgd, va, Read), Fill::Mapped { exec: false });
        }
        // Until the queued TLBI runs, a walk cache may still follow them into the reused pages.
        let mut bad = Vec::new();
        for (ipa, level) in stale {
            pool.reach(ipa, level, LEN, &mut bad);
        }
        assert!(bad.is_empty(), "stale descriptors reach: {bad:?}");
    }

    #[test]
    fn a_starved_level_relevels_with_a_vm_flush() {
        let (mut mem, pgd, _) = setup();
        let m = mem.view(LEN);
        let pool = Pool::new(16 * P as usize);
        let mut s = pool.shadow();
        // One path, then 12 more leaf tables: every page has a level, most of them 0.
        let near = |k: u64| (5 << 39) + (k << 21);
        let far = |k: u64| (6 + k) << 39;
        for k in 0..13 {
            mem.map(pgd, near(k), pte(data(k), R | U | A));
        }
        for k in 0..5 {
            mem.map(pgd, far(k), pte(data(16 + k), R | U | A));
        }
        for k in 0..13 {
            assert_eq!(s.fill(&m, pgd, near(k), Read), Fill::Mapped { exec: false });
            assert_eq!(s.take_pending(), TlbOp::None);
        }
        assert_eq!(pool.tables(s.root_ipa()).len(), 16, "the pool is full");
        assert_eq!(s.clear_all(), TlbOp::Asid);
        // The first far path takes the one free table of levels 2 and 1; the second finds none
        // while 12 leaf tables are free.
        assert!(!s.would_relevel(far(0)));
        assert_eq!(s.fill(&m, pgd, far(0), Read), Fill::Mapped { exec: false });
        assert_eq!(s.take_pending(), TlbOp::None);
        assert!(s.would_relevel(far(1)));
        // The re-level writes only zeros: every word is what it was, or 0, until the VM flush.
        let before = pool.words();
        assert_eq!(s.fill(&m, pgd, far(1), Read), Fill::Relevelled);
        for (k, (was, now)) in before.iter().zip(pool.words()).enumerate() {
            assert!(
                now == *was || now == 0,
                "word {k}: 0x{was:x} became 0x{now:x}"
            );
        }
        assert_eq!(pool.tables(s.root_ipa()), vec![(s.root_ipa(), 3)]);
        assert_eq!(s.leaf(far(1)), None);
        assert_eq!(s.take_pending(), TlbOp::Vm);
        assert_eq!(s.take_pending(), TlbOp::None);
        // After the flush the same fill maps.
        assert_eq!(s.fill(&m, pgd, far(1), Read), Fill::Mapped { exec: false });
        assert_eq!(s.take_pending(), TlbOp::None);
        assert_eq!(
            pool.leaves(s.root_ipa()),
            vec![(far(1), s.leaf(far(1)).unwrap())]
        );
        // Later fills are correct.
        for va in [far(2), far(3), far(4), near(0)] {
            assert_eq!(s.fill(&m, pgd, va, Read), Fill::Mapped { exec: false });
            assert_eq!(s.take_pending(), TlbOp::None);
        }
        let leaves = pool.leaves(s.root_ipa());
        assert_eq!(leaves.len(), 5);
        for (va, d) in leaves {
            assert_eq!(
                reference(&mem, LEN, pgd, va, Read),
                Some(d & OA),
                "va 0x{va:x}"
            );
        }
        assert!(s.compare(&m, pgd).is_empty());
    }

    /// A change to the kernel's leaf that the shadow has not been flushed for.
    struct Change {
        what: &'static str,
        flags: u64,
        access: AccessKind,
        change: fn(u64) -> u64,
        /// What the kernel's tables give after it.
        kernel: Walk,
    }

    #[test]
    fn compare_reports_each_change_the_shadow_has_not_seen() {
        let rw = R | W | U | A | D;
        let changes = [
            Change {
                what: "RW D=1 to RO",
                flags: rw,
                access: Write,
                change: |e| e & !W,
                kernel: kleaf(data(0), true, false, false, true),
            },
            Change {
                what: "D cleared",
                flags: rw,
                access: Write,
                change: |e| e & !D,
                kernel: kleaf(data(0), true, true, false, false),
            },
            Change {
                what: "U cleared",
                flags: R | U | A,
                access: Read,
                change: |e| e & !U,
                kernel: Walk::Fault,
            },
            Change {
                what: "A cleared",
                flags: R | U | A,
                access: Read,
                change: |e| e & !A,
                kernel: Walk::Fault,
            },
            Change {
                what: "invalidated",
                flags: R | U | A,
                access: Read,
                change: |_| 0,
                kernel: Walk::Fault,
            },
            Change {
                what: "OA changed",
                flags: R | U | A,
                access: Read,
                change: |e| e + (1 << 10),
                kernel: kleaf(data(1), true, false, false, false),
            },
            Change {
                what: "X removed",
                flags: R | X | U | A,
                access: Exec,
                change: |e| e & !X,
                kernel: kleaf(data(0), true, false, false, false),
            },
        ];
        for c in changes {
            let (mut mem, pgd, pool) = setup();
            let m = mem.view(LEN);
            let mut s = pool.shadow();
            let va = GROUP + 5 * P;
            let slot = mem.slot(pgd, va);
            mem.set(slot, pte(data(0), c.flags));
            assert!(
                matches!(s.fill(&m, pgd, va, c.access), Fill::Mapped { .. }),
                "{}",
                c.what
            );
            assert!(
                s.compare(&m, pgd).is_empty(),
                "{}: before the change",
                c.what
            );
            let shadow = s.leaf(va).unwrap();
            mem.set(slot, (c.change)(mem.get(slot)));
            let found = s.compare(&m, pgd);
            assert_eq!(found.len(), 1, "{}: {found:x?}", c.what);
            assert_eq!((found[0].va, found[0].shadow), (va, shadow), "{}", c.what);
            assert_eq!(found[0].kernel, c.kernel, "{}", c.what);
        }
    }

    #[test]
    fn compare_reports_a_shadow_entry_it_did_not_make() {
        let (mut mem, pgd, pool) = setup();
        let m = mem.view(LEN);
        let mut s = pool.shadow();
        let va = GROUP;
        mem.map(pgd, va, pte(data(0), R | W | U | A | D));
        assert_eq!(s.fill(&m, pgd, va, Write), Fill::Mapped { exec: false });
        let root = s.root_ipa();
        let l2 = pool.entry(root, idx(va, 3)).unwrap() & OA;
        let l1 = pool.entry(l2, idx(va, 2)).unwrap() & OA;
        let l0 = pool.entry(l1, idx(va, 1)).unwrap() & OA;
        let block = data(0) | 0b01 | AP_EL0_RW | (0b11 << 8) | (1 << 10) | NG;
        let leaf = s.leaf(va).unwrap();
        let kernel = kleaf(data(0), true, true, false, true);
        // (table, index, what goes there, the va compare names, what the kernel gives it)
        let wrong = [
            (
                root,
                idx(va, 3),
                pool.entry(root, idx(va, 3)).unwrap() | 1 << 61,
                va & !((1 << 39) - 1),
                Walk::Fault,
            ),
            (
                l2,
                idx(va, 2),
                pool.entry(l2, idx(va, 2)).unwrap() | 1 << 63,
                va & !((1 << 30) - 1),
                Walk::Fault,
            ),
            (l1, idx(va, 1), block, va & !((1 << 21) - 1), Walk::Fault),
            (l0, idx(va, 0), leaf & !NG, va, kernel),
            (l0, idx(va, 0), leaf & !(1 << 53), va, kernel),
        ];
        for (table, i, d, at, kernel) in wrong {
            let good = pool.entry(table, i).unwrap();
            pool.set_entry(table, i, d);
            let want = Mismatch {
                va: at,
                shadow: d,
                kernel,
            };
            assert_eq!(s.compare(&m, pgd), vec![want], "0x{d:x}");
            pool.set_entry(table, i, good);
            assert!(s.compare(&m, pgd).is_empty());
        }
    }

    #[test]
    fn the_judge_reads_rights_and_page_from_the_descriptor() {
        let pa = data(3);
        let page = |r, w, x, d| kleaf(pa, r, w, x, d);
        let ro = pa | LEAF_BITS | AP_EL0_RO | UXN;
        let rw = pa | LEAF_BITS | AP_EL0_RW | UXN;
        let rx = pa | LEAF_BITS | AP_EL0_RO;
        let xonly = pa | LEAF_BITS | AP_EL1_ONLY;
        // As much as the walk allows, or less.
        assert!(judge(ro, &page(true, false, false, false)));
        assert!(judge(rw, &page(true, true, false, true)));
        assert!(judge(rx, &page(true, false, true, false)));
        assert!(judge(xonly, &page(false, false, true, false)));
        assert!(judge(ro, &page(true, true, true, true)), "less");
        assert!(judge(0, &Walk::Fault), "no entry grants nothing");
        // An EL0 right the walk lacks.
        let more = [
            (
                rw,
                page(true, false, false, true),
                "write on a read-only page",
            ),
            (rw, page(true, true, false, false), "write with D clear"),
            (
                rx,
                page(true, false, false, false),
                "exec on an exec-never page",
            ),
            (xonly, page(true, true, false, true), "exec on a data page"),
            (
                ro,
                page(false, false, true, false),
                "read on an exec-only page",
            ),
            (ro, Walk::Fault, "a leaf where the kernel has none"),
        ];
        for (d, w, what) in more {
            assert!(!judge(d, &w), "{what}");
        }
        // Another page, or attributes other than the shadow's.
        assert!(
            !judge(ro + P, &page(true, true, true, true)),
            "output address"
        );
        for bit in [
            1 << 1,
            1 << 2,
            1 << 8,
            1 << 10,
            NG,
            1 << 52,
            1 << 53,
            1 << 55,
        ] {
            assert!(
                !judge(ro ^ bit, &page(true, true, true, true)),
                "bit 0x{bit:x}"
            );
        }
    }

    #[test]
    fn a_fill_into_another_slot_is_judged_for_that_slots_page() {
        let (mut mem, pgd, pool) = setup();
        let m = mem.view(LEN);
        let mut s = pool.shadow();
        s.record_fills();
        let (va, next) = (GROUP + 5 * P, GROUP + 6 * P);
        let e = pte(data(0), R | W | U | A | D);
        mem.map(pgd, va, e);
        assert_eq!(s.fill(&m, pgd, va, Write), Fill::Mapped { exec: false });
        assert!(s.check_fills(&m, pgd).is_empty());
        // A leaf for va stored one slot on, as a buggy fill would: next's page is not mapped.
        let (page, i) = s.slot_of(va).unwrap();
        let d = s.leaf(va).unwrap();
        s.store(page, i + 1, d);
        s.note_fill(va, page, i + 1, e);
        let want = Mismatch {
            va: next,
            shadow: d,
            kernel: Walk::Fault,
        };
        assert_eq!(s.check_fills(&m, pgd), vec![want]);
        // Once the kernel maps next to the same page with the same rights, the leaf is allowed.
        mem.map(pgd, next, e);
        s.note_fill(va, page, i + 1, e);
        assert!(s.check_fills(&m, pgd).is_empty());
    }

    #[test]
    fn compare_ignores_an_entry_that_grants_less() {
        let (mut mem, pgd, pool) = setup();
        let m = mem.view(LEN);
        let mut s = pool.shadow();
        let (clean, xonly) = (GROUP, GROUP + 64 * P);
        let cs = mem.slot(pgd, clean);
        mem.set(cs, pte(data(0), R | W | U | A));
        let xs = mem.slot(pgd, xonly);
        mem.set(xs, pte(data(1), X | U | A));
        assert_eq!(s.fill(&m, pgd, clean, Read), Fill::Mapped { exec: false });
        assert_eq!(s.fill(&m, pgd, xonly, Exec), Fill::Mapped { exec: true });
        // The kernel gains D on one and R W on the other, a gain this CPU is not flushed for.
        mem.set(cs, pte(data(0), R | W | U | A | D));
        mem.set(xs, pte(data(1), R | W | X | U | A | D));
        assert!(s.compare(&m, pgd).is_empty());
        assert_eq!(rights(s.leaf(clean)), Some((AP_EL0_RO, false)));
        assert_eq!(rights(s.leaf(xonly)), Some((AP_EL1_ONLY, true)));
    }

    // ---- random trees --------------------------------------------------------------------------

    struct Rng(u64);

    impl Rng {
        fn next(&mut self) -> u64 {
            let mut x = self.0;
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            self.0 = x;
            x
        }
        fn below(&mut self, n: u64) -> u64 {
            self.next() % n
        }
        fn pct(&mut self, p: u64) -> bool {
            self.below(100) < p
        }
    }

    const VA_MASK: u64 = (1 << 48) - 1;

    /// A random kernel tree in a memory of `MEM_PAGES`, viewed through its first `len` bytes.
    struct Tree {
        pgd: u64,
        len: u64,
        vas: Vec<u64>,
        /// Entries written: (address, level, a va under it).
        slots: Vec<(u64, u32, u64)>,
        /// Some table is reachable by two paths, so a change there needs a flush of everything.
        aliased: bool,
        /// Pages written, to zero before the next tree.
        used: u64,
    }

    impl Tree {
        fn put(&mut self, mem: &mut Mem, pa: u64, e: u64) {
            mem.set(pa, e);
            self.used |= 1 << (pa / P);
        }

        /// A zeroed page nothing uses yet: mostly inside the view, sometimes past its end.
        fn new_table(&mut self, rng: &mut Rng) -> u64 {
            let inside = self.len / P;
            let mut k = if rng.pct(90) {
                rng.below(inside)
            } else {
                rng.below(MEM_PAGES)
            };
            while (self.used >> k) & 1 != 0 {
                k = (k + 1) % MEM_PAGES;
            }
            self.used |= 1 << k;
            k * P
        }
    }

    /// A page inside the view, across its end, past it, or anywhere a PPN reaches.
    fn random_pa(rng: &mut Rng, len: u64) -> u64 {
        match rng.below(20) {
            0 => len & !(P - 1),
            1 => len.next_multiple_of(P) + rng.below(MEM_PAGES) * P,
            2 => (rng.next() & PPN44) << 12,
            _ => rng.below(len / P) * P,
        }
    }

    /// Bits a pointer carries that kwemu ignores (U, G, A, D, software, above the PPN).
    fn junk(rng: &mut Rng) -> u64 {
        let mut j = rng.next() & (U | G | A | D | 3 << 8);
        if rng.pct(10) {
            j |= rng.next() << 54;
        }
        j
    }

    fn pointer(rng: &mut Rng, pa: u64) -> u64 {
        ((pa >> 12) << 10) | V | junk(rng)
    }

    fn random_leaf(rng: &mut Rng, len: u64) -> u64 {
        let mut f = 0;
        for (bit, p) in [
            (V, 97),
            (R, 80),
            (W, 50),
            (X, 35),
            (U, 95),
            (A, 90),
            (D, 60),
            (G, 20),
            (3 << 8, 20),
        ] {
            if rng.pct(p) {
                f |= bit;
            }
        }
        if rng.pct(10) {
            f |= rng.next() << 54;
        }
        ((random_pa(rng, len) >> 12) << 10) | f
    }

    fn random_tree(rng: &mut Rng, mem: &mut Mem, old: u64) -> Tree {
        for k in 0..MEM_PAGES {
            if old >> k & 1 != 0 {
                mem.zero_page(k * P);
            }
        }
        let mut len = (MEM_PAGES / 2 + rng.below(MEM_PAGES / 2 + 1)) * P;
        if rng.pct(20) {
            len -= 8 * (1 + rng.below(511));
        }
        let mut t = Tree {
            pgd: 0,
            len,
            vas: Vec::new(),
            slots: Vec::new(),
            aliased: false,
            used: 0,
        };
        t.pgd = if rng.pct(3) {
            t.aliased = true;
            random_pa(rng, len)
        } else {
            t.new_table(rng)
        };
        let mut regions = [0, 1].map(|_| rng.next() & VA_MASK & !((1 << 21) - 1));
        if rng.pct(50) {
            // Another 2 MiB in the first region's 1 GiB: a second leaf table under one table.
            regions[1] = (regions[0] & !((1 << 30) - 1)) | (regions[1] & ((1 << 30) - 1));
        }
        for _ in 0..1 + rng.below(10) {
            let va = if rng.pct(10) {
                rng.next() & VA_MASK & !(P - 1)
            } else {
                regions[rng.below(2) as usize] + rng.below(512) * P
            };
            t.vas.push(va);
            let mut table = t.pgd;
            for level in (0..=3u32).rev() {
                if !table.is_multiple_of(P) || table + P > mem.cap {
                    break;
                }
                let a = table + idx(va, level) * 8;
                let e = mem.get(a);
                if level == 0 {
                    if e == 0 || rng.pct(30) {
                        let leaf = random_leaf(rng, len);
                        t.put(mem, a, leaf);
                        t.slots.push((a, 0, va));
                    }
                    break;
                }
                if e & V != 0 {
                    if e & (R | W | X) != 0 {
                        break;
                    }
                    table = ((e >> 10) & PPN44) << 12;
                    continue;
                }
                let e = match rng.below(100) {
                    0..=2 => random_leaf(rng, len) | R,
                    3..=5 => {
                        t.aliased = true;
                        let pa = random_pa(rng, len);
                        pointer(rng, pa)
                    }
                    6 => rng.next() & !V,
                    _ => {
                        let pa = t.new_table(rng);
                        pointer(rng, pa)
                    }
                };
                t.put(mem, a, e);
                t.slots.push((a, level, va));
                if e & V == 0 || e & (R | W | X) != 0 {
                    break;
                }
                table = ((e >> 10) & PPN44) << 12;
            }
        }
        t
    }

    /// A va to look up: a mapped one, its neighbours, its group, anywhere, or past 2^48.
    fn pick_va(rng: &mut Rng, t: &Tree) -> u64 {
        let va = t.vas[rng.below(t.vas.len() as u64) as usize];
        match rng.below(12) {
            0 => va.wrapping_add(P),
            1 => va.wrapping_sub(P),
            2 => (va & !(64 * P - 1)) + rng.below(64) * P + rng.below(P),
            3 => rng.next() & VA_MASK,
            4 => va | 1 << (48 + rng.below(16)),
            _ => va + rng.below(P),
        }
    }

    fn pick_access(rng: &mut Rng) -> AccessKind {
        [Read, Write, Exec][rng.below(3) as usize]
    }

    const TREES: u64 = 100_000;

    #[test]
    fn reference_walker_agrees() {
        let start = std::time::Instant::now();
        let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
        let mut mem = Mem::new(MEM_PAGES * P);
        let mut used = 0;
        let mut allowed = 0u64;
        let mut checked = 0u64;
        for _ in 0..TREES {
            let t = random_tree(&mut rng, &mut mem, used);
            used = t.used;
            let m = mem.view(t.len);
            for _ in 0..8 {
                let va = pick_va(&mut rng, &t);
                let w = walk(&m, t.pgd, va);
                for a in [Read, Write, Exec] {
                    let mine = match w {
                        Walk::Leaf { pa, .. } if w.allows(a) => Some(pa),
                        _ => None,
                    };
                    let theirs = reference(&mem, t.len, t.pgd, va, a);
                    assert_eq!(
                        mine, theirs,
                        "va 0x{va:x} {a:?} pgd 0x{:x} len 0x{:x}: {w:?}",
                        t.pgd, t.len
                    );
                    allowed += u64::from(theirs.is_some());
                    checked += 1;
                }
            }
        }
        // The trees must reach leaves often enough to mean something.
        assert!(
            allowed * 20 > checked,
            "{allowed} of {checked} lookups allowed"
        );
        let took = start.elapsed();
        println!("reference walker: {TREES} trees, {checked} lookups, {allowed} allowed, {took:?}");
    }

    #[test]
    fn fuzz_never_maps_outside_memory_or_grants_more() {
        let start = std::time::Instant::now();
        let mut rng = Rng(0x2545_f491_4f6c_dd1d);
        let mut mem = Mem::new(MEM_PAGES * P);
        // Seven pages: two paths and one more table, so fills drop the tree and re-level the pool.
        let pool = Pool::new(7 * P as usize);
        let mut s = pool.shadow();
        let mut used = 0;
        let (mut fills, mut mapped, mut drops, mut relevels) = (0u64, 0u64, 0u64, 0u64);
        // Each pool page's table level, which only a re-level may change (the pool invariant).
        let mut levels = [None; 7];
        for _ in 0..TREES {
            let mut t = random_tree(&mut rng, &mut mem, used);
            s.clear_all();
            s.take_pending();
            for _ in 0..4 {
                if rng.pct(30) && !t.slots.is_empty() {
                    mutate(&mut rng, &mut mem, &mut t, &mut s);
                }
                let m = mem.view(t.len);
                let (va, a) = (pick_va(&mut rng, &t), pick_access(&mut rng));
                let told = s.would_relevel(va);
                let words = pool.words();
                let f = s.fill(&m, t.pgd, va, a);
                let theirs = reference(&mem, t.len, t.pgd, va, a);
                fills += 1;
                let op = s.take_pending();
                // Told exactly, but for a fill the kernel's tables refuse before any table is made.
                let relevelled = op == TlbOp::Vm;
                // A re-level writes only zeros, and maps nothing.
                if relevelled {
                    assert_eq!(f, Fill::Relevelled, "va 0x{va:x}");
                    for (k, (was, now)) in words.iter().zip(pool.words()).enumerate() {
                        assert!(
                            now == *was || now == 0,
                            "word {k}: 0x{was:x} became 0x{now:x}"
                        );
                    }
                }
                assert!(
                    told == relevelled || told && matches!(f, Fill::Fault(_)),
                    "va 0x{va:x}: told {told}, {op:?} after {f:?}"
                );
                match op {
                    TlbOp::Asid => drops += 1,
                    TlbOp::Vm => {
                        relevels += 1;
                        levels = [None; 7];
                    }
                    _ => {}
                }
                for (ipa, level) in pool.tables(s.root_ipa()) {
                    let page = ((ipa - POOL_IPA) / P) as usize;
                    let was = *levels[page].get_or_insert(level);
                    assert_eq!(was, level, "page {page} changed level with no re-level");
                }
                match f {
                    Fill::Mapped { .. } | Fill::Upgraded { .. } => {
                        mapped += 1;
                        let pa = theirs.unwrap_or_else(|| {
                            panic!("va 0x{va:x} {a:?} mapped, kernel says fault")
                        });
                        assert_eq!(s.leaf(va).map(|d| d & OA), Some(pa));
                    }
                    Fill::Fault(k) => {
                        assert_eq!(k, a);
                        assert_eq!(theirs, None, "va 0x{va:x} {a:?} faulted, kernel allows it");
                    }
                    Fill::Relevelled => assert_eq!(s.leaf(va), None),
                }
                let bad = s.compare(&m, t.pgd);
                assert!(bad.is_empty(), "compare: {bad:x?}");
                for (lva, d) in pool.leaves(s.root_ipa()) {
                    let oa = d & OA;
                    assert!(
                        oa + P <= t.len,
                        "va 0x{lva:x} maps 0x{oa:x} past 0x{:x}",
                        t.len
                    );
                    assert_eq!(d & !(AP | UXN | OA), LEAF_BITS, "va 0x{lva:x}: 0x{d:x}");
                    let ap = d & AP;
                    let grants = [
                        (Read, ap == AP_EL0_RO || ap == AP_EL0_RW),
                        (Write, ap == AP_EL0_RW),
                        (Exec, d & UXN == 0),
                    ];
                    for (k, granted) in grants {
                        if granted {
                            let r = reference(&mem, t.len, t.pgd, lva, k);
                            assert_eq!(r, Some(oa), "va 0x{lva:x} grants {k:?}: 0x{d:x}");
                        }
                    }
                }
            }
            used = t.used;
        }
        assert!(mapped * 10 > fills, "{mapped} of {fills} fills mapped");
        assert!(drops > 0, "no fill found the pool full");
        assert!(relevels > 0, "no fill re-levelled the pool");
        let took = start.elapsed();
        println!(
            "fuzz: {TREES} trees, {fills} fills, {mapped} mapped, {drops} drops, \
             {relevels} re-levels, {took:?}"
        );
    }

    /// Changes one entry as a kernel would and flushes what it covers, or sets D on a leaf
    /// with no flush here, as another CPU's fault path does.
    fn mutate(rng: &mut Rng, mem: &mut Mem, t: &mut Tree, s: &mut Shadow) {
        let (a, level, va) = t.slots[rng.below(t.slots.len() as u64) as usize];
        let e = mem.get(a);
        if level == 0 && rng.pct(50) {
            t.put(mem, a, e | D);
            return;
        }
        let new = match rng.below(4) {
            0 => 0,
            1 => random_leaf(rng, t.len),
            2 => {
                let pa = random_pa(rng, t.len);
                pointer(rng, pa)
            }
            _ => e ^ 1 << rng.below(64),
        };
        if level > 0 && new & V != 0 && new & (R | W | X) == 0 {
            t.aliased = true;
        }
        t.put(mem, a, new);
        if t.aliased {
            s.clear_all();
        } else {
            let span = 1u64 << (12 + 9 * level);
            let start = va & !(span - 1);
            s.clear_range(start, start + span);
        }
    }
}
