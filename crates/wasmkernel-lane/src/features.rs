// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The host CPU the lane runs on, and the CPU user code is told about (design 6.7, 6.8): kwemu's.

use crate::Off;

/// kwemu's CTR_EL0 (F13): 64-byte lines, IDC = DIC = 0.
const KWEMU_CTR: u64 = 0x8444_c004;
/// CTR_EL0's line-size fields, log2 of words: IminLine and DminLine.
const CTR_LINES: [u32; 2] = [0, 16];
/// DCZID_EL0 of kwemu: a 64-byte block (BS = 4), DZP clear.
const KWEMU_DCZID: u64 = 4;

/// What the host CPU offers the lane, read at VM creation (6.7's probe; facts row l).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HostCpu {
    pub lse: bool,
    pub lse2: bool,
    pub asid16: bool,
    pub pan: bool,
    pub e0pd: bool,
    pub gran4: bool,
    pub ctr: u64,
    pub dczid: u64,
}

impl HostCpu {
    /// Reads the ID registers through the feature-register API, which needs no VM (facts row l).
    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    pub(crate) fn probe(hv: &crate::hvf::Hv) -> Result<HostCpu, Off> {
        use crate::hvf::feature;
        let reg = |r| {
            hv.feature_reg(r)
                .map_err(|e| Off::Failed(format!("hv_vcpu_config_get_feature_reg({r}): {e}")))
        };
        let field = |v: u64, shift: u32| (v >> shift) & 0xf;
        let (isar0, mmfr0) = (
            reg(feature::ID_AA64ISAR0_EL1)?,
            reg(feature::ID_AA64MMFR0_EL1)?,
        );
        let (mmfr1, mmfr2) = (
            reg(feature::ID_AA64MMFR1_EL1)?,
            reg(feature::ID_AA64MMFR2_EL1)?,
        );
        Ok(HostCpu {
            lse: field(isar0, 20) >= 2,
            lse2: field(mmfr2, 32) >= 1,
            asid16: field(mmfr0, 4) == 2,
            pan: field(mmfr1, 20) >= 1,
            e0pd: field(mmfr2, 60) >= 1,
            gran4: field(mmfr0, 28) != 0xf,
            ctr: reg(feature::CTR_EL0)?,
            dczid: reg(feature::DCZID_EL0)?,
        })
    }

    /// The lane needs LSE (C9: kwemu's 128-bit pairs) and the 4 KiB granule (6.6).
    pub(crate) fn usable(&self) -> Result<(), Off> {
        if !self.lse {
            return Err(Off::NoLse);
        }
        if !self.gran4 {
            return Err(Off::Failed("host CPU lacks the 4 KiB granule".into()));
        }
        Ok(())
    }

    /// DC ZVA runs natively only with kwemu's block (6.7).
    pub(crate) fn dze(&self) -> bool {
        dze_allowed(self.dczid)
    }
}

/// Test knobs, also behind the `test-hooks` feature so wasmkernel's tests can reach them.
#[cfg(any(test, feature = "test-hooks"))]
impl HostCpu {
    /// This host's probe, for a test to change one field of.
    pub fn of_this_host() -> Result<HostCpu, Off> {
        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        {
            HostCpu::probe(crate::hvf::hv()?)
        }
        #[cfg(not(all(target_arch = "aarch64", target_os = "macos")))]
        {
            Err(Off::Failed("no lane backend on this host".into()))
        }
    }
}

/// The CTR_EL0 user code reads: kwemu's, with a line size lowered to the real one if smaller,
/// since a larger line would skip lines in a cache-maintenance loop (6.8).
pub(crate) fn ctr_for_guest(real: u64) -> u64 {
    CTR_LINES.iter().fold(KWEMU_CTR, |v, &shift| {
        let line = |c: u64| (c >> shift) & 0xf;
        v & !(0xf << shift) | line(v).min(line(real)) << shift
    })
}

/// DC ZVA may run natively (SCTLR_EL1.DZE) only with kwemu's 64-byte block and DZP clear.
pub(crate) fn dze_allowed(dczid: u64) -> bool {
    dczid & 0x1f == KWEMU_DCZID
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The real value on this Mac (facts row l): 64-byte lines, IDC = 1, TminLine set.
    const M5_CTR: u64 = 0x9_9444_c004;

    #[test]
    fn ctr_for_guest_is_kwemus_on_this_mac() {
        assert_eq!(ctr_for_guest(M5_CTR), KWEMU_CTR);
    }

    #[test]
    fn ctr_for_guest_lowers_only_smaller_lines() {
        // IminLine 32 bytes (3), DminLine 16 bytes (2).
        let small = M5_CTR & !0xf_000f | 2 << 16 | 3;
        assert_eq!(ctr_for_guest(small), 0x8442_c003);
        // Lines of 128 bytes stay at kwemu's 64.
        let large = M5_CTR & !0xf_000f | 5 << 16 | 5;
        assert_eq!(ctr_for_guest(large), KWEMU_CTR);
        // IDC, DIC, TminLine, ERG and CWG of the host never reach user code.
        assert_eq!(ctr_for_guest(u64::MAX), KWEMU_CTR);
        assert_eq!(ctr_for_guest(0), KWEMU_CTR & !0xf_000f);
    }

    #[test]
    fn dc_zva_is_native_only_with_a_64_byte_block() {
        assert!(dze_allowed(4));
        for dczid in [0, 3, 5, 9, 4 | 1 << 4] {
            assert!(!dze_allowed(dczid), "DCZID_EL0 {dczid:#x}");
        }
    }

    #[test]
    fn a_host_needs_lse_and_the_4k_granule() {
        let h = HostCpu {
            lse: true,
            lse2: false,
            asid16: false,
            pan: false,
            e0pd: false,
            gran4: true,
            ctr: M5_CTR,
            dczid: 4,
        };
        assert_eq!(h.usable(), Ok(()));
        assert_eq!(HostCpu { lse: false, ..h }.usable(), Err(Off::NoLse));
        assert!(matches!(
            HostCpu { gran4: false, ..h }.usable(),
            Err(Off::Failed(_))
        ));
    }
}
