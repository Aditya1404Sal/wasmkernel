// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Decode an EL0 exception's ESR and FAR into what the host does next.

/// How the faulting instruction touched memory.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum AccessKind {
    Read,
    Write,
    Exec,
}

/// Which stage-1 fault the abort reports.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum AbortKind {
    Translation,
    Permission,
    Alignment,
}

/// The host's next step for one exception.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Decoded {
    Syscall,
    Abort {
        far: u64,
        access: AccessKind,
        kind: AbortKind,
    },
    PcAlign,
    Brk {
        imm: u16,
    },
    Emulate,
    Wfx,
    Fatal(&'static str),
}

const EC_SHIFT: u32 = 26;
const ISS_WNR: u64 = 1 << 6;
const ISS_CM: u64 = 1 << 8;
/// FAR not valid: the abort carries no address.
const ISS_FNV: u64 = 1 << 10;

/// Clear the tag byte when bit 55 is clear (TBI0).
pub(crate) fn untag(far: u64) -> u64 {
    if far & (1 << 55) == 0 {
        far & 0x00ff_ffff_ffff_ffff
    } else {
        far
    }
}

/// Classify a fault status code; `None` is not a fault the host can serve.
fn fault_kind(fsc: u64, data: bool) -> Option<AbortKind> {
    match fsc {
        0x04..=0x07 => Some(AbortKind::Translation),
        0x0d..=0x0f => Some(AbortKind::Permission),
        0x21 if data => Some(AbortKind::Alignment),
        _ => None,
    }
}

/// Decode an exception taken from EL0. Never panics: the guest controls both values.
pub(crate) fn decode(esr: u64, far: u64) -> Decoded {
    let ec = (esr >> EC_SHIFT) & 0x3f;
    let iss = esr & 0x01ff_ffff;
    match ec {
        0x15 => Decoded::Syscall,
        0x24 | 0x20 if iss & ISS_FNV != 0 => Decoded::Fatal("abort with an invalid FAR"),
        0x24 => {
            let Some(kind) = fault_kind(iss & 0x3f, true) else {
                return Decoded::Fatal("data abort with an unserved status");
            };
            let access = if iss & ISS_WNR != 0 && iss & ISS_CM == 0 {
                AccessKind::Write
            } else {
                AccessKind::Read
            };
            Decoded::Abort {
                far: untag(far),
                access,
                kind,
            }
        }
        0x20 => match fault_kind(iss & 0x3f, false) {
            Some(kind) => Decoded::Abort {
                far: untag(far),
                access: AccessKind::Exec,
                kind,
            },
            None => Decoded::Fatal("instruction abort with an unserved status"),
        },
        0x22 => Decoded::PcAlign,
        0x3c => Decoded::Brk {
            imm: (iss & 0xffff) as u16,
        },
        0x00 | 0x18 | 0x19 | 0x1d | 0x07 | 0x0d | 0x1c | 0x0e | 0x2c => Decoded::Emulate,
        0x01 => Decoded::Wfx,
        _ => Decoded::Fatal("unexpected exception class"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn svc_is_a_syscall() {
        assert_eq!(decode(0x5600_0000, 0), Decoded::Syscall);
    }

    #[test]
    fn data_abort_translation_read() {
        assert_eq!(
            decode(0x9200_0007, 0x4008_0000),
            Decoded::Abort {
                far: 0x4008_0000,
                access: AccessKind::Read,
                kind: AbortKind::Translation
            }
        );
    }

    #[test]
    fn data_abort_with_wnr_is_a_write() {
        assert_eq!(
            decode(0x9200_0047, 0x4008_0000),
            Decoded::Abort {
                far: 0x4008_0000,
                access: AccessKind::Write,
                kind: AbortKind::Translation
            }
        );
    }

    #[test]
    fn data_abort_permission() {
        assert_eq!(
            decode(0x9200_000f, 0x4002_f000),
            Decoded::Abort {
                far: 0x4002_f000,
                access: AccessKind::Read,
                kind: AbortKind::Permission
            }
        );
        assert_eq!(
            decode(0x9200_004f, 0x4002_f000),
            Decoded::Abort {
                far: 0x4002_f000,
                access: AccessKind::Write,
                kind: AbortKind::Permission
            }
        );
    }

    #[test]
    fn alignment_status_is_alignment() {
        assert_eq!(
            decode(0x9200_0021, 0x1001),
            Decoded::Abort {
                far: 0x1001,
                access: AccessKind::Read,
                kind: AbortKind::Alignment
            }
        );
        assert_eq!(
            decode(0x9200_0061, 0x1001),
            Decoded::Abort {
                far: 0x1001,
                access: AccessKind::Write,
                kind: AbortKind::Alignment
            }
        );
    }

    #[test]
    fn cache_maintenance_abort_is_a_read() {
        // DC CVAU: CM and WnR both set, as this Mac reports it.
        assert_eq!(
            decode(0x9200_0147, 0x4008_0000),
            Decoded::Abort {
                far: 0x4008_0000,
                access: AccessKind::Read,
                kind: AbortKind::Translation
            }
        );
    }

    #[test]
    fn instruction_abort_is_exec() {
        assert_eq!(
            decode(0x8200_0007, 0x4008_0000),
            Decoded::Abort {
                far: 0x4008_0000,
                access: AccessKind::Exec,
                kind: AbortKind::Translation
            }
        );
    }

    #[test]
    fn far_top_byte_is_cleared_when_bit_55_is_clear() {
        let Decoded::Abort { far, .. } = decode(0x9200_0007, 0xab00_0000_4008_0000) else {
            panic!("not an abort");
        };
        assert_eq!(far, 0x4008_0000);
        let Decoded::Abort { far, .. } = decode(0x9200_0007, 0xff80_0000_0000_1000) else {
            panic!("not an abort");
        };
        assert_eq!(far, 0xff80_0000_0000_1000);
    }

    #[test]
    fn pc_alignment() {
        assert_eq!(decode(0x8a00_0000, 0x4002_1202), Decoded::PcAlign);
    }

    #[test]
    fn brk_carries_its_immediate() {
        assert_eq!(decode(0xf200_0005, 0), Decoded::Brk { imm: 5 });
        assert_eq!(decode(0xf200_ffff, 0), Decoded::Brk { imm: 0xffff });
    }

    #[test]
    fn emulate_classes() {
        for ec in [0x00u64, 0x18, 0x19, 0x1d, 0x07, 0x0d, 0x1c, 0x0e, 0x2c] {
            assert_eq!(
                decode((ec << 26) | (1 << 25), 0),
                Decoded::Emulate,
                "{ec:#x}"
            );
        }
        // Real values from this Mac (tests/facts.rs prints them).
        for esr in [0x0200_0000, 0x6230_0001, 0x7600_0000, 0x1fe0_0000] {
            assert_eq!(decode(esr, 0), Decoded::Emulate, "{esr:#x}");
        }
    }

    #[test]
    fn wfi_and_wfe_are_wfx() {
        assert_eq!(decode(0x07e0_0000, 0), Decoded::Wfx);
        assert_eq!(decode(0x07e0_0001, 0), Decoded::Wfx);
    }

    #[test]
    fn unserved_statuses_are_fatal() {
        assert!(matches!(decode(0x9200_0010, 0), Decoded::Fatal(_)));
        assert!(matches!(decode(0x9200_0009, 0), Decoded::Fatal(_)));
        assert!(matches!(decode(0x8200_0021, 0), Decoded::Fatal(_)));
        assert!(matches!(decode(0x9600_000f, 0), Decoded::Fatal(_)));
    }

    #[test]
    fn an_abort_with_an_invalid_far_is_fatal() {
        // FnV (ISS bit 10): FAR holds no address.
        assert!(matches!(
            decode(0x9200_0407, 0x4008_0000),
            Decoded::Fatal(_)
        ));
        assert!(matches!(
            decode(0x8200_0407, 0x4008_0000),
            Decoded::Fatal(_)
        ));
        assert!(matches!(
            decode(0x9200_0421, 0x4008_0000),
            Decoded::Fatal(_)
        ));
    }

    #[test]
    fn reserved_classes_are_fatal_not_panics() {
        for ec in 0u64..=0x3f {
            for iss in [0u64, 0x1ff_ffff, 0x47, 0x21] {
                let _ = decode((ec << 26) | iss, u64::MAX);
            }
        }
        for ec in [0x02u64, 0x03, 0x04, 0x11, 0x16, 0x21, 0x25, 0x30, 0x3f] {
            assert!(matches!(decode(ec << 26, 0), Decoded::Fatal(_)), "{ec:#x}");
        }
        let _ = decode(u64::MAX, u64::MAX);
    }
}
