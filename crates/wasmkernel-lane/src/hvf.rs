// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Hypervisor.framework on arm64 macOS, loaded at run time: checked wrappers, and `Hvf`.
//! Public but hidden so that `tests/facts.rs` measures these exact calls.

use std::ffi::{CStr, c_void};
use std::fmt;
use std::marker::PhantomData;
use std::ptr;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicBool, Ordering};

use crate::Off;
use crate::backend::{Backend, ExitHandle, MapFlags, RawExit, SysReg};

/// A failed call's `hv_return_t`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct HvError(pub i32);

impl HvError {
    pub const ERROR: HvError = HvError(0xfae9_4001_u32 as i32);
    pub const BUSY: HvError = HvError(0xfae9_4002_u32 as i32);
    pub const BAD_ARGUMENT: HvError = HvError(0xfae9_4003_u32 as i32);
    pub const ILLEGAL_GUEST_STATE: HvError = HvError(0xfae9_4004_u32 as i32);
    pub const NO_RESOURCES: HvError = HvError(0xfae9_4005_u32 as i32);
    pub const NO_DEVICE: HvError = HvError(0xfae9_4006_u32 as i32);
    pub const DENIED: HvError = HvError(0xfae9_4007_u32 as i32);
    pub const EXISTS: HvError = HvError(0xfae9_4008_u32 as i32);
    pub const UNSUPPORTED: HvError = HvError(0xfae9_400f_u32 as i32);

    /// The SDK's name for the code (arm64/hv/hv_kern_types.h).
    pub fn name(self) -> &'static str {
        match self {
            HvError::ERROR => "HV_ERROR",
            HvError::BUSY => "HV_BUSY",
            HvError::BAD_ARGUMENT => "HV_BAD_ARGUMENT",
            HvError::ILLEGAL_GUEST_STATE => "HV_ILLEGAL_GUEST_STATE",
            HvError::NO_RESOURCES => "HV_NO_RESOURCES",
            HvError::NO_DEVICE => "HV_NO_DEVICE",
            HvError::DENIED => "HV_DENIED",
            HvError::EXISTS => "HV_EXISTS",
            HvError::UNSUPPORTED => "HV_UNSUPPORTED",
            _ => "unknown hv_return_t",
        }
    }
}

impl fmt::Display for HvError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} (0x{:08x})", self.name(), self.0 as u32)
    }
}

impl fmt::Debug for HvError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

impl std::error::Error for HvError {}

fn check(code: i32) -> Result<(), HvError> {
    if code == 0 {
        Ok(())
    } else {
        Err(HvError(code))
    }
}

/// `hv_memory_flags_t`.
pub const MEMORY_READ: u64 = 1 << 0;
pub const MEMORY_WRITE: u64 = 1 << 1;
pub const MEMORY_EXEC: u64 = 1 << 2;

/// `hv_reg_t`: X0..X30 are 0..30.
pub mod reg {
    pub const PC: u32 = 31;
    pub const FPCR: u32 = 32;
    pub const FPSR: u32 = 33;
    pub const CPSR: u32 = 34;

    pub const fn x(n: u32) -> u32 {
        n
    }
}

/// `hv_sys_reg_t` values the lane and the facts probe use.
pub mod sys {
    pub const MDSCR_EL1: u16 = 0x8012;
    pub const MIDR_EL1: u16 = 0xc000;
    pub const ID_AA64PFR0_EL1: u16 = 0xc020;
    pub const ID_AA64PFR1_EL1: u16 = 0xc021;
    pub const ID_AA64ISAR0_EL1: u16 = 0xc030;
    pub const ID_AA64ISAR1_EL1: u16 = 0xc031;
    pub const ID_AA64MMFR0_EL1: u16 = 0xc038;
    pub const ID_AA64MMFR1_EL1: u16 = 0xc039;
    pub const ID_AA64MMFR2_EL1: u16 = 0xc03a;
    pub const SCTLR_EL1: u16 = 0xc080;
    pub const CPACR_EL1: u16 = 0xc082;
    pub const TTBR0_EL1: u16 = 0xc100;
    pub const TTBR1_EL1: u16 = 0xc101;
    pub const TCR_EL1: u16 = 0xc102;
    pub const SPSR_EL1: u16 = 0xc200;
    pub const ELR_EL1: u16 = 0xc201;
    pub const SP_EL0: u16 = 0xc208;
    pub const ESR_EL1: u16 = 0xc290;
    pub const FAR_EL1: u16 = 0xc300;
    pub const MAIR_EL1: u16 = 0xc510;
    pub const VBAR_EL1: u16 = 0xc600;
    pub const TPIDR_EL1: u16 = 0xc684;
    pub const CNTKCTL_EL1: u16 = 0xc708;
    pub const TPIDR_EL0: u16 = 0xde82;
    pub const TPIDRRO_EL0: u16 = 0xde83;
    pub const CNTV_CTL_EL0: u16 = 0xdf19;
    pub const CNTV_CVAL_EL0: u16 = 0xdf1a;
    pub const SP_EL1: u16 = 0xe208;
}

/// `hv_exit_reason_t`.
pub mod exit_reason {
    pub const CANCELED: u32 = 0;
    pub const EXCEPTION: u32 = 1;
    pub const VTIMER_ACTIVATED: u32 = 2;
    pub const UNKNOWN: u32 = 3;
}

/// `hv_feature_reg_t`: the values a vCPU would see, readable without a VM.
pub mod feature {
    pub const ID_AA64DFR0_EL1: u32 = 0;
    pub const ID_AA64DFR1_EL1: u32 = 1;
    pub const ID_AA64ISAR0_EL1: u32 = 2;
    pub const ID_AA64ISAR1_EL1: u32 = 3;
    pub const ID_AA64MMFR0_EL1: u32 = 4;
    pub const ID_AA64MMFR1_EL1: u32 = 5;
    pub const ID_AA64MMFR2_EL1: u32 = 6;
    pub const ID_AA64PFR0_EL1: u32 = 7;
    pub const ID_AA64PFR1_EL1: u32 = 8;
    pub const CTR_EL0: u32 = 9;
    pub const CLIDR_EL1: u32 = 10;
    pub const DCZID_EL0: u32 = 11;
}

/// `hv_interrupt_type_t`.
const INTERRUPT_IRQ: u32 = 0;

/// `hv_vcpu_exit_t`; the exception part starts at offset 8 as in C.
#[repr(C)]
struct ExitRecord {
    reason: u32,
    syndrome: u64,
    virtual_address: u64,
    physical_address: u64,
}

/// What a run left in the exit record.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Exit {
    pub reason: u32,
    pub syndrome: u64,
    pub va: u64,
    pub ipa: u64,
}

/// The framework's binary. It is opened at run time, so a binary that links the lane still starts
/// on a macOS without the calls this file needs.
const FRAMEWORK: &CStr = c"/System/Library/Frameworks/Hypervisor.framework/Hypervisor";

unsafe extern "C" {
    /// Releases an OS object such as a VM or vCPU configuration (os/object.h, in libSystem).
    fn os_release(object: *mut c_void);
}

fn dl_error() -> String {
    // SAFETY: no arguments; returns null or a C string valid until the next dl call on this thread.
    let e = unsafe { libc::dlerror() };
    if e.is_null() {
        return "unknown error".to_string();
    }
    // SAFETY: a non-null dlerror result is a NUL-terminated string, read before any other dl call.
    unsafe { CStr::from_ptr(e) }.to_string_lossy().into_owned()
}

/// Opens the framework at `path`; the handle is never closed.
fn open(path: &CStr) -> Result<*mut c_void, Off> {
    // SAFETY: `path` is NUL-terminated; dlopen has no other precondition.
    let lib = unsafe { libc::dlopen(path.as_ptr(), libc::RTLD_NOW | libc::RTLD_LOCAL) };
    if lib.is_null() {
        return Err(Off::Failed(format!(
            "cannot load Hypervisor.framework: {}",
            dl_error()
        )));
    }
    Ok(lib)
}

fn symbol(lib: *mut c_void, name: &CStr) -> Result<*mut c_void, Off> {
    // SAFETY: `lib` is a live dlopen handle (never closed) and `name` is NUL-terminated.
    let p = unsafe { libc::dlsym(lib, name.as_ptr()) };
    if p.is_null() {
        return Err(Off::Failed(format!(
            "{} missing: Hypervisor.framework of macOS 13 or later is needed",
            name.to_string_lossy()
        )));
    }
    Ok(p)
}

/// Declares the table of framework functions, each field named after its C symbol.
macro_rules! framework_fns {
    ($($name:ident: fn($($arg:ty),*) -> $ret:ty;)*) => {
        struct Fns {
            $($name: unsafe extern "C" fn($($arg),*) -> $ret,)*
        }

        impl Fns {
            fn resolve(lib: *mut c_void) -> Result<Fns, Off> {
                Ok(Fns {
                    $($name: {
                        let name = concat!(stringify!($name), "\0");
                        let name = CStr::from_bytes_with_nul(name.as_bytes())
                            .map_err(|e| Off::Failed(e.to_string()))?;
                        let p = symbol(lib, name)?;
                        // SAFETY: the framework exports this symbol as a function with this C
                        // signature (the SDK's hv_*.h headers).
                        unsafe {
                            std::mem::transmute::<*mut c_void, unsafe extern "C" fn($($arg),*) -> $ret>(p)
                        }
                    },)*
                })
            }
        }
    };
}

framework_fns! {
    hv_vm_create: fn(*mut c_void) -> i32;
    hv_vm_destroy: fn() -> i32;
    hv_vm_map: fn(*mut c_void, u64, usize, u64) -> i32;
    hv_vm_unmap: fn(u64, usize) -> i32;
    hv_vm_get_max_vcpu_count: fn(*mut u32) -> i32;
    hv_vm_config_create: fn() -> *mut c_void;
    hv_vm_config_set_ipa_size: fn(*mut c_void, u32) -> i32;
    hv_vm_config_get_max_ipa_size: fn(*mut u32) -> i32;
    hv_vm_config_get_default_ipa_size: fn(*mut u32) -> i32;
    hv_vcpu_config_create: fn() -> *mut c_void;
    hv_vcpu_config_get_feature_reg: fn(*mut c_void, u32, *mut u64) -> i32;
    hv_vcpu_create: fn(*mut u64, *mut *mut ExitRecord, *mut c_void) -> i32;
    hv_vcpu_destroy: fn(u64) -> i32;
    hv_vcpu_run: fn(u64) -> i32;
    hv_vcpus_exit: fn(*const u64, u32) -> i32;
    hv_vcpu_get_reg: fn(u64, u32, *mut u64) -> i32;
    hv_vcpu_set_reg: fn(u64, u32, u64) -> i32;
    hv_vcpu_get_sys_reg: fn(u64, u16, *mut u64) -> i32;
    hv_vcpu_set_sys_reg: fn(u64, u16, u64) -> i32;
    hv_vcpu_get_pending_interrupt: fn(u64, u32, *mut bool) -> i32;
    hv_vcpu_set_pending_interrupt: fn(u64, u32, bool) -> i32;
    hv_vcpu_get_vtimer_mask: fn(u64, *mut bool) -> i32;
    hv_vcpu_set_vtimer_mask: fn(u64, bool) -> i32;
    hv_vcpu_get_vtimer_offset: fn(u64, *mut u64) -> i32;
    hv_vcpu_set_vtimer_offset: fn(u64, u64) -> i32;
}

/// Hypervisor.framework's functions, resolved once for the process.
pub struct Hv {
    f: Fns,
}

static HV: OnceLock<Result<Hv, Off>> = OnceLock::new();

/// The framework, loaded on first use. A missing library or function is `Off::Failed` naming it.
pub fn hv() -> Result<&'static Hv, Off> {
    HV.get_or_init(|| {
        Ok(Hv {
            f: Fns::resolve(open(FRAMEWORK)?)?,
        })
    })
    .as_ref()
    .map_err(Off::clone)
}

fn read_u32(call: unsafe extern "C" fn(*mut u32) -> i32) -> Result<u32, HvError> {
    let mut v = 0;
    // SAFETY: `call` writes one u32 through a valid pointer.
    check(unsafe { call(&mut v) })?;
    Ok(v)
}

impl Hv {
    /// Creates the process's VM, with the default IPA size or `ipa_bits`.
    ///
    /// # Safety
    /// This bypasses the owner slot that `Hvf` holds: only a process that never makes an `Hvf`
    /// (the facts probe) may call it, and it must destroy what it made.
    pub unsafe fn vm_create(&self, ipa_bits: Option<u32>) -> Result<(), HvError> {
        let Some(bits) = ipa_bits else {
            // SAFETY: a null configuration asks for the defaults.
            return check(unsafe { (self.f.hv_vm_create)(ptr::null_mut()) });
        };
        // SAFETY: no arguments; returns a retained object or null.
        let config = unsafe { (self.f.hv_vm_config_create)() };
        if config.is_null() {
            return Err(HvError::NO_RESOURCES);
        }
        // SAFETY: `config` is the live object made above.
        let mut done = check(unsafe { (self.f.hv_vm_config_set_ipa_size)(config, bits) });
        if done.is_ok() {
            // SAFETY: as above.
            done = check(unsafe { (self.f.hv_vm_create)(config) });
        }
        // SAFETY: this function holds the only reference it took, and drops it once.
        unsafe { os_release(config) };
        done
    }

    /// # Safety
    /// As `vm_create`: never while an `Hvf` owns the VM.
    pub unsafe fn vm_destroy(&self) -> Result<(), HvError> {
        // SAFETY: no arguments; the framework refuses if the process has no VM.
        check(unsafe { (self.f.hv_vm_destroy)() })
    }

    pub fn default_ipa_bits(&self) -> Result<u32, HvError> {
        read_u32(self.f.hv_vm_config_get_default_ipa_size)
    }

    pub fn max_ipa_bits(&self) -> Result<u32, HvError> {
        read_u32(self.f.hv_vm_config_get_max_ipa_size)
    }

    pub fn max_vcpu_count(&self) -> Result<u32, HvError> {
        read_u32(self.f.hv_vm_get_max_vcpu_count)
    }

    /// Maps host `[host, host + len)` at guest physical `[ipa, ipa + len)` with `MEMORY_*` flags.
    ///
    /// # Safety
    /// The host range stays allocated until it is unmapped or the VM ends, and while mapped the
    /// host holds no Rust reference into it: the guest reads and writes it at any time.
    pub unsafe fn vm_map(
        &self,
        host: *mut u8,
        ipa: u64,
        len: usize,
        flags: u64,
    ) -> Result<(), HvError> {
        // SAFETY: the caller keeps the range alive while mapped; the framework checks the rest.
        check(unsafe { (self.f.hv_vm_map)(host.cast::<c_void>(), ipa, len, flags) })
    }

    pub fn vm_unmap(&self, ipa: u64, len: usize) -> Result<(), HvError> {
        // SAFETY: plain values; unmapping never frees host memory.
        check(unsafe { (self.f.hv_vm_unmap)(ipa, len) })
    }

    /// Forces the listed vCPUs out of their current run, or out of their next one if not running.
    pub fn vcpus_exit(&self, ids: &[u64]) -> Result<(), HvError> {
        let count = u32::try_from(ids.len()).map_err(|_| HvError::BAD_ARGUMENT)?;
        // SAFETY: `ids` holds `count` vCPU ids; the framework checks each one.
        check(unsafe { (self.f.hv_vcpus_exit)(ids.as_ptr(), count) })
    }

    /// A `feature::*` register as a new vCPU would see it.
    pub fn feature_reg(&self, reg: u32) -> Result<u64, HvError> {
        // SAFETY: no arguments; returns a retained object or null.
        let config = unsafe { (self.f.hv_vcpu_config_create)() };
        if config.is_null() {
            return Err(HvError::NO_RESOURCES);
        }
        let mut v = 0;
        // SAFETY: `config` is live and `v` is a valid out-pointer.
        let done = check(unsafe { (self.f.hv_vcpu_config_get_feature_reg)(config, reg, &mut v) });
        // SAFETY: this function holds the only reference it took, and drops it once.
        unsafe { os_release(config) };
        done.map(|()| v)
    }

    /// Runs vCPU `id` from the calling thread, which may not be the one that made it.
    ///
    /// # Safety
    /// For probing only: the vCPU's own thread must not use it during the call.
    pub unsafe fn run_on_any_thread(&self, id: u64) -> Result<(), HvError> {
        // SAFETY: the caller keeps the owner thread away; the framework checks the id and thread.
        check(unsafe { (self.f.hv_vcpu_run)(id) })
    }

    /// A vCPU bound to the calling thread.
    pub fn vcpu_create(&'static self) -> Result<Vcpu, HvError> {
        let mut id = 0;
        let mut exit = ptr::null_mut();
        // SAFETY: both out-pointers are valid; a null configuration asks for the defaults.
        check(unsafe { (self.f.hv_vcpu_create)(&mut id, &mut exit, ptr::null_mut()) })?;
        Ok(Vcpu {
            hv: self,
            id,
            exit,
            _thread: PhantomData,
        })
    }
}

/// A vCPU. Hypervisor.framework binds it to the thread that made it (L1), so it is not `Send`.
pub struct Vcpu {
    hv: &'static Hv,
    id: u64,
    exit: *const ExitRecord,
    _thread: PhantomData<*const ()>,
}

impl Vcpu {
    pub fn id(&self) -> u64 {
        self.id
    }

    pub fn run(&mut self) -> Result<Exit, HvError> {
        // SAFETY: this thread made the vCPU; the guest writes only memory whose mapper keeps it alive.
        check(unsafe { (self.hv.f.hv_vcpu_run)(self.id) })?;
        Ok(self.exit())
    }

    /// The exit record of the last run.
    pub fn exit(&self) -> Exit {
        // SAFETY: the framework keeps the record until hv_vcpu_destroy (in Drop); only runs on
        // this thread write it.
        let e = unsafe { ptr::read_volatile(self.exit) };
        Exit {
            reason: e.reason,
            syndrome: e.syndrome,
            va: e.virtual_address,
            ipa: e.physical_address,
        }
    }

    pub fn reg(&self, reg: u32) -> Result<u64, HvError> {
        let mut v = 0;
        // SAFETY: owner thread; valid out-pointer; the framework checks `reg`.
        check(unsafe { (self.hv.f.hv_vcpu_get_reg)(self.id, reg, &mut v) })?;
        Ok(v)
    }

    pub fn set_reg(&mut self, reg: u32, v: u64) -> Result<(), HvError> {
        // SAFETY: owner thread; plain values.
        check(unsafe { (self.hv.f.hv_vcpu_set_reg)(self.id, reg, v) })
    }

    pub fn sys_reg(&self, reg: u16) -> Result<u64, HvError> {
        let mut v = 0;
        // SAFETY: owner thread; valid out-pointer; the framework checks `reg`.
        check(unsafe { (self.hv.f.hv_vcpu_get_sys_reg)(self.id, reg, &mut v) })?;
        Ok(v)
    }

    pub fn set_sys_reg(&mut self, reg: u16, v: u64) -> Result<(), HvError> {
        // SAFETY: owner thread; plain values.
        check(unsafe { (self.hv.f.hv_vcpu_set_sys_reg)(self.id, reg, v) })
    }

    pub fn pending_irq(&self) -> Result<bool, HvError> {
        let mut on = false;
        // SAFETY: owner thread; valid out-pointer.
        check(unsafe {
            (self.hv.f.hv_vcpu_get_pending_interrupt)(self.id, INTERRUPT_IRQ, &mut on)
        })?;
        Ok(on)
    }

    pub fn set_pending_irq(&mut self, on: bool) -> Result<(), HvError> {
        // SAFETY: owner thread; plain values.
        check(unsafe { (self.hv.f.hv_vcpu_set_pending_interrupt)(self.id, INTERRUPT_IRQ, on) })
    }

    pub fn vtimer_masked(&self) -> Result<bool, HvError> {
        let mut masked = false;
        // SAFETY: owner thread; valid out-pointer.
        check(unsafe { (self.hv.f.hv_vcpu_get_vtimer_mask)(self.id, &mut masked) })?;
        Ok(masked)
    }

    pub fn set_vtimer_mask(&mut self, masked: bool) -> Result<(), HvError> {
        // SAFETY: owner thread; plain values.
        check(unsafe { (self.hv.f.hv_vcpu_set_vtimer_mask)(self.id, masked) })
    }

    pub fn vtimer_offset(&self) -> Result<u64, HvError> {
        let mut off = 0;
        // SAFETY: owner thread; valid out-pointer.
        check(unsafe { (self.hv.f.hv_vcpu_get_vtimer_offset)(self.id, &mut off) })?;
        Ok(off)
    }

    pub fn set_vtimer_offset(&mut self, off: u64) -> Result<(), HvError> {
        // SAFETY: owner thread; plain values.
        check(unsafe { (self.hv.f.hv_vcpu_set_vtimer_offset)(self.id, off) })
    }
}

impl Vcpu {
    /// Sets an engine register, with the framework's error.
    pub(crate) fn set(&mut self, r: SysReg, v: u64) -> Result<(), HvError> {
        match target(r) {
            Target::Reg(n) => self.set_reg(n, v),
            Target::Sys(n) => self.set_sys_reg(n, v),
        }
    }

    pub(crate) fn get(&self, r: SysReg) -> Result<u64, HvError> {
        match target(r) {
            Target::Reg(n) => self.reg(n),
            Target::Sys(n) => self.sys_reg(n),
        }
    }
}

impl Drop for Vcpu {
    fn drop(&mut self) {
        // SAFETY: owner thread (the type is not Send); the id is not used after this.
        let done = check(unsafe { (self.hv.f.hv_vcpu_destroy)(self.id) });
        debug_assert!(done.is_ok(), "hv_vcpu_destroy: {done:?}");
    }
}

/// The process's VM as the engine's `Backend`. It holds the owner slot (6.3): one VM per
/// process (facts row a), and making an `Hvf` is the crate's only way to one.
pub(crate) struct Hvf {
    hv: &'static Hv,
}

static OWNER: AtomicBool = AtomicBool::new(false);

/// Kicks one vCPU through `hv_vcpus_exit`, which any thread may call.
#[derive(Clone)]
#[allow(dead_code, reason = "kicks arrive with plan Task 6")]
pub(crate) struct HvfExit {
    hv: &'static Hv,
    id: u64,
}

impl ExitHandle for HvfExit {
    fn force_exit(&self) {
        // A kick may race the vCPU's destruction; the error for a stale id changes nothing.
        let _ = self.hv.vcpus_exit(&[self.id]);
    }
}

enum Target {
    Reg(u32),
    Sys(u16),
}

fn target(r: SysReg) -> Target {
    use SysReg::*;
    Target::Sys(match r {
        Pc => return Target::Reg(reg::PC),
        Pstate => return Target::Reg(reg::CPSR),
        SctlrEl1 => sys::SCTLR_EL1,
        TcrEl1 => sys::TCR_EL1,
        Ttbr0El1 => sys::TTBR0_EL1,
        Ttbr1El1 => sys::TTBR1_EL1,
        MairEl1 => sys::MAIR_EL1,
        CpacrEl1 => sys::CPACR_EL1,
        CntkctlEl1 => sys::CNTKCTL_EL1,
        MdscrEl1 => sys::MDSCR_EL1,
        TpidrroEl0 => sys::TPIDRRO_EL0,
        VbarEl1 => sys::VBAR_EL1,
        TpidrEl1 => sys::TPIDR_EL1,
        SpEl1 => sys::SP_EL1,
        SpEl0 => sys::SP_EL0,
        ElrEl1 => sys::ELR_EL1,
        SpsrEl1 => sys::SPSR_EL1,
        EsrEl1 => sys::ESR_EL1,
        FarEl1 => sys::FAR_EL1,
        CntvCtlEl0 => sys::CNTV_CTL_EL0,
        CntvCvalEl0 => sys::CNTV_CVAL_EL0,
        IdAa64Pfr0El1 => sys::ID_AA64PFR0_EL1,
        IdAa64Isar0El1 => sys::ID_AA64ISAR0_EL1,
        IdAa64Mmfr0El1 => sys::ID_AA64MMFR0_EL1,
        IdAa64Mmfr1El1 => sys::ID_AA64MMFR1_EL1,
        IdAa64Mmfr2El1 => sys::ID_AA64MMFR2_EL1,
    })
}

fn raw_exit(x: Exit) -> RawExit {
    const EC_HVC64: u64 = 0x16;
    match x.reason {
        exit_reason::EXCEPTION if (x.syndrome >> 26) & 0x3f == EC_HVC64 => {
            RawExit::Hvc(x.syndrome as u16)
        }
        exit_reason::EXCEPTION => RawExit::Exception(x.syndrome),
        exit_reason::VTIMER_ACTIVATED => RawExit::Vtimer,
        exit_reason::CANCELED => RawExit::Canceled,
        reason => RawExit::Other {
            reason,
            syndrome: x.syndrome,
        },
    }
}

impl Backend for Hvf {
    type Vcpu = Vcpu;
    type Exit = HvfExit;

    fn create_vm(ipa_bits: u32) -> Result<Self, Off> {
        let hv = hv()?;
        if OWNER
            .compare_exchange(false, true, Ordering::AcqRel, Ordering::Acquire)
            .is_err()
        {
            return Err(Off::VmTaken);
        }
        // SAFETY: the owner slot taken above makes this the process's only VM maker.
        let made = unsafe { hv.vm_create(Some(ipa_bits)) };
        if made.is_err() {
            OWNER.store(false, Ordering::Release);
        }
        match made {
            Ok(()) => Ok(Hvf { hv }),
            Err(HvError::DENIED) => Err(Off::NoEntitlement),
            Err(HvError::BUSY) => Err(Off::VmTaken),
            Err(e) => Err(Off::Failed(format!("hv_vm_create: {e}"))),
        }
    }

    unsafe fn map(&self, host: *mut u8, ipa: u64, len: usize, flags: MapFlags) -> Result<(), Off> {
        let mut hv = 0;
        for (f, bit) in [
            (MapFlags::READ, MEMORY_READ),
            (MapFlags::WRITE, MEMORY_WRITE),
            (MapFlags::EXEC, MEMORY_EXEC),
        ] {
            if flags.contains(f) {
                hv |= bit;
            }
        }
        // SAFETY: the caller keeps the range alive while mapped (this function's contract).
        unsafe { self.hv.vm_map(host, ipa, len, hv) }
            .map_err(|e| Off::Failed(format!("hv_vm_map: {e}")))
    }

    fn unmap(&self, ipa: u64, len: usize) {
        let done = self.hv.vm_unmap(ipa, len);
        debug_assert!(done.is_ok(), "hv_vm_unmap: {done:?}");
    }

    fn vcpu_create(&self) -> Result<Vcpu, Off> {
        self.hv
            .vcpu_create()
            .map_err(|e| Off::Failed(format!("hv_vcpu_create: {e}")))
    }

    fn run(&self, v: &mut Vcpu) -> RawExit {
        match v.run() {
            Ok(x) => raw_exit(x),
            Err(e) => RawExit::Other {
                reason: e.0 as u32,
                syndrome: 0,
            },
        }
    }

    fn set_sys(&self, v: &mut Vcpu, reg: SysReg, val: u64) {
        let done = match target(reg) {
            Target::Reg(r) => v.set_reg(r, val),
            Target::Sys(r) => v.set_sys_reg(r, val),
        };
        debug_assert!(done.is_ok(), "set {reg:?}: {done:?}");
    }

    fn get_sys(&self, v: &Vcpu, reg: SysReg) -> u64 {
        let got = match target(reg) {
            Target::Reg(r) => v.reg(r),
            Target::Sys(r) => v.sys_reg(r),
        };
        debug_assert!(got.is_ok(), "get {reg:?}: {got:?}");
        got.unwrap_or(0)
    }

    fn set_pending_irq(&self, v: &mut Vcpu, on: bool) {
        let done = v.set_pending_irq(on);
        debug_assert!(done.is_ok(), "hv_vcpu_set_pending_interrupt: {done:?}");
    }

    fn vtimer_offset(&self, v: &mut Vcpu, off: u64) {
        let done = v.set_vtimer_offset(off);
        debug_assert!(done.is_ok(), "hv_vcpu_set_vtimer_offset: {done:?}");
    }

    fn exit_handle(&self, v: &Vcpu) -> HvfExit {
        HvfExit {
            hv: self.hv,
            id: v.id(),
        }
    }
}

impl Drop for Hvf {
    fn drop(&mut self) {
        // SAFETY: this Hvf owns the slot, so the VM is its own; its vCPUs are gone (their owners
        // hold the Lane that holds this).
        let done = unsafe { self.hv.vm_destroy() };
        debug_assert!(done.is_ok(), "hv_vm_destroy: {done:?}");
        // A VM that would not go keeps the slot: a new one could not be made anyway.
        if done.is_ok() {
            OWNER.store(false, Ordering::Release);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::VM_LOCK;
    use std::sync::PoisonError;

    unsafe extern "C" {
        fn sys_icache_invalidate(start: *mut c_void, len: usize);
    }

    const PAGE: usize = 16 << 10;
    const CODE_IPA: u64 = 0x1_0000;
    const EL1H_MASKED: u64 = 0x3c5;
    const HVC_7: u32 = 0xd400_00e2;

    /// One host page holding `hvc #7`, freed on drop.
    struct CodePage(*mut u8);

    impl CodePage {
        fn new() -> CodePage {
            // SAFETY: an anonymous private mapping, checked below.
            let p = unsafe {
                libc::mmap(
                    ptr::null_mut(),
                    PAGE,
                    libc::PROT_READ | libc::PROT_WRITE,
                    libc::MAP_ANON | libc::MAP_PRIVATE,
                    -1,
                    0,
                )
            };
            assert_ne!(p, libc::MAP_FAILED);
            // SAFETY: the page is ours and 4-aligned; then cleaned for instruction fetches.
            unsafe {
                ptr::write(p.cast::<u32>(), HVC_7);
                sys_icache_invalidate(p, 4);
            }
            CodePage(p.cast())
        }
    }

    impl Drop for CodePage {
        fn drop(&mut self) {
            // SAFETY: the mapping made in `new`, unmapped once.
            unsafe { libc::munmap(self.0.cast(), PAGE) };
        }
    }

    #[test]
    fn a_missing_library_or_function_is_failed_with_its_name() {
        let lib = open(FRAMEWORK).expect("the framework opens");
        assert_eq!(
            symbol(lib, c"hv_no_such_call").err(),
            Some(Off::Failed(
                "hv_no_such_call missing: Hypervisor.framework of macOS 13 or later is needed"
                    .into()
            ))
        );
        assert!(symbol(lib, c"hv_vm_create").is_ok());
        let missing = open(c"/nonexistent/Hypervisor.framework/Hypervisor").err();
        assert!(
            matches!(&missing, Some(Off::Failed(t)) if t.starts_with("cannot load Hypervisor.framework: ")),
            "{missing:?}"
        );
        assert!(hv().is_ok(), "the whole table resolves on this Mac");
    }

    #[test]
    fn a_second_vm_in_the_process_is_vm_taken() {
        let _g = VM_LOCK.lock().unwrap_or_else(PoisonError::into_inner);
        let vm = Hvf::create_vm(36).expect("a VM (signed test binary)");
        assert_eq!(Hvf::create_vm(36).err(), Some(Off::VmTaken));
        drop(vm);
        drop(Hvf::create_vm(36).expect("the slot is free again"));
    }

    #[test]
    fn backend_runs_to_an_hvc_and_keeps_a_kick_made_before_the_run() {
        let _g = VM_LOCK.lock().unwrap_or_else(PoisonError::into_inner);
        let page = CodePage::new();
        let vm = Hvf::create_vm(36).expect("a VM (signed test binary)");
        // SAFETY: `page` outlives the mapping: it is unmapped below, before `page` drops.
        unsafe { vm.map(page.0, CODE_IPA, PAGE, MapFlags::READ | MapFlags::EXEC) }.unwrap();
        let mut v = vm.vcpu_create().unwrap();
        vm.set_sys(&mut v, SysReg::Pc, CODE_IPA);
        vm.set_sys(&mut v, SysReg::Pstate, EL1H_MASKED);
        assert_eq!(vm.run(&mut v), RawExit::Hvc(7));
        assert_eq!(
            vm.get_sys(&v, SysReg::Pc),
            CODE_IPA + 4,
            "the run continues after the HVC"
        );

        vm.set_sys(&mut v, SysReg::TpidrEl1, 0x1234);
        assert_eq!(vm.get_sys(&v, SysReg::TpidrEl1), 0x1234);
        vm.vtimer_offset(&mut v, 5);
        assert_eq!(v.vtimer_offset(), Ok(5));
        vm.set_pending_irq(&mut v, true);
        vm.set_pending_irq(&mut v, false);

        // Facts (c): a kick made while the vCPU is out ends its next run at once.
        let kick = vm.exit_handle(&v);
        std::thread::spawn(move || kick.force_exit())
            .join()
            .unwrap();
        vm.set_sys(&mut v, SysReg::Pc, CODE_IPA);
        assert_eq!(vm.run(&mut v), RawExit::Canceled);
        assert_eq!(vm.run(&mut v), RawExit::Hvc(7), "the kick is used up");

        drop(v);
        vm.unmap(CODE_IPA, PAGE);
    }
}
