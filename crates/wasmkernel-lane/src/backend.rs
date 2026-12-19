// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The hypervisor seam: what the engine asks of Hypervisor.framework or KVM, in neither's terms.

use std::ops::BitOr;

use crate::Off;

/// Stage-2 rights of a mapping.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct MapFlags(u8);

impl MapFlags {
    pub(crate) const READ: MapFlags = MapFlags(1);
    pub(crate) const WRITE: MapFlags = MapFlags(2);
    pub(crate) const EXEC: MapFlags = MapFlags(4);

    pub(crate) fn contains(self, other: MapFlags) -> bool {
        self.0 & other.0 == other.0
    }
}

impl BitOr for MapFlags {
    type Output = MapFlags;

    fn bitor(self, rhs: MapFlags) -> MapFlags {
        MapFlags(self.0 | rhs.0)
    }
}

/// The vCPU registers the host sets or reads: the VM's fixed registers, the entry state and the
/// exception registers. EL0's registers live in the stub's save area instead.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum SysReg {
    Pc,
    Pstate,
    SctlrEl1,
    TcrEl1,
    Ttbr0El1,
    Ttbr1El1,
    MairEl1,
    CpacrEl1,
    CntkctlEl1,
    MdscrEl1,
    TpidrroEl0,
    VbarEl1,
    TpidrEl1,
    SpEl1,
    SpEl0,
    ElrEl1,
    SpsrEl1,
    EsrEl1,
    FarEl1,
    CntvCtlEl0,
    CntvCvalEl0,
    IdAa64Pfr0El1,
    IdAa64Isar0El1,
    IdAa64Mmfr0El1,
    IdAa64Mmfr1El1,
    IdAa64Mmfr2El1,
}

/// Why a vCPU run returned.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum RawExit {
    /// The guest ran `hvc #imm`: the stub's way out.
    Hvc(u16),
    /// The virtual timer reached its compare value (the slice deadline, 6.5).
    Vtimer,
    /// An `ExitHandle` stopped the run.
    Canceled,
    /// The guest took an exception to the hypervisor other than HVC, with its syndrome.
    Exception(u64),
    /// Anything else, raw, for the fatal line. A failed run call puts its error code in `reason`.
    Other { reason: u32, syndrome: u64 },
}

/// Stops a vCPU's current or next run, from any thread.
pub(crate) trait ExitHandle: Send + Sync {
    fn force_exit(&self);
}

/// One VM and its vCPUs. Dropping it destroys the VM; its vCPUs must be gone first.
pub(crate) trait Backend: Sized {
    /// Made, run and dropped on one thread (L1).
    type Vcpu;
    type Exit: ExitHandle + Clone + 'static;

    fn create_vm(ipa_bits: u32) -> Result<Self, Off>;

    /// Maps host `[host, host + len)` at guest physical `[ipa, ipa + len)`.
    ///
    /// # Safety
    /// The host range stays allocated until it is unmapped or the VM ends, and while mapped the
    /// host holds no Rust reference into it: the guest reads and writes it at any time.
    unsafe fn map(&self, host: *mut u8, ipa: u64, len: usize, flags: MapFlags) -> Result<(), Off>;

    fn unmap(&self, ipa: u64, len: usize);

    fn vcpu_create(&self) -> Result<Self::Vcpu, Off>;

    fn run(&self, v: &mut Self::Vcpu) -> RawExit;

    fn set_sys(&self, v: &mut Self::Vcpu, reg: SysReg, val: u64);

    fn get_sys(&self, v: &Self::Vcpu, reg: SysReg) -> u64;

    /// Asserts or deasserts the vCPU's virtual IRQ line.
    fn set_pending_irq(&self, v: &mut Self::Vcpu, on: bool);

    /// The guest's CNTVCT_EL0 is the host counter minus `off`.
    fn vtimer_offset(&self, v: &mut Self::Vcpu, off: u64);

    fn exit_handle(&self, v: &Self::Vcpu) -> Self::Exit;
}
