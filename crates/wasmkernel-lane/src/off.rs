// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Why the lane is off: the reasons of design 6.11, each with its log text.

use std::fmt;

/// A reason the lane cannot run this machine; kwemu runs user code instead.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Off {
    NotAarch64,
    NoLse,
    NoEntitlement,
    /// The detail (the open error) is for logs; `Display` keeps 6.11's text.
    NoKvm(String),
    VmTaken,
    NoLaneKernel,
    NotShared,
    IsaMasked,
    /// Any other failure, with its text.
    Failed(String),
}

impl Off {
    /// The probe's answer for this reason: a negative Linux errno (the guest's numbers, not the host's).
    pub fn errno(&self) -> i32 {
        const EPERM: i32 = 1;
        const EIO: i32 = 5;
        const EBUSY: i32 = 16;
        const ENODEV: i32 = 19;
        const EINVAL: i32 = 22;
        const ENOSYS: i32 = 38;
        const EOPNOTSUPP: i32 = 95;
        -match self {
            Off::NotAarch64 | Off::NoLse | Off::NoKvm(_) => ENODEV,
            Off::NoEntitlement => EPERM,
            Off::VmTaken => EBUSY,
            Off::NoLaneKernel => ENOSYS,
            Off::NotShared => EINVAL,
            Off::IsaMasked => EOPNOTSUPP,
            Off::Failed(_) => EIO,
        }
    }
}

impl fmt::Display for Off {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Off::NotAarch64 => "x86_64 host",
            Off::NoLse => "host CPU lacks LSE",
            Off::NoEntitlement => "no hypervisor entitlement",
            Off::NoKvm(_) => "/dev/kvm missing or not writable",
            Off::VmTaken => "another machine in this process holds the macOS VM",
            Off::NoLaneKernel => "this kernel has no lane support",
            Off::NotShared => "not a shared memory",
            Off::IsaMasked => "kw.isa= masks features",
            Off::Failed(why) => why,
        })
    }
}

impl std::error::Error for Off {}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn off_texts_match_6_11() {
        assert_eq!(Off::NotAarch64.to_string(), "x86_64 host");
        assert_eq!(Off::NoLse.to_string(), "host CPU lacks LSE");
        assert_eq!(Off::NoEntitlement.to_string(), "no hypervisor entitlement");
        assert_eq!(
            Off::NoKvm("ENOENT".into()).to_string(),
            "/dev/kvm missing or not writable"
        );
        assert_eq!(
            Off::VmTaken.to_string(),
            "another machine in this process holds the macOS VM"
        );
        assert_eq!(
            Off::NoLaneKernel.to_string(),
            "this kernel has no lane support"
        );
        assert_eq!(Off::NotShared.to_string(), "not a shared memory");
        assert_eq!(Off::IsaMasked.to_string(), "kw.isa= masks features");
        assert_eq!(
            Off::Failed("hv_vm_map: HV_BAD_ARGUMENT".into()).to_string(),
            "hv_vm_map: HV_BAD_ARGUMENT"
        );
    }

    /// Only arm64 macOS has a backend; elsewhere `open` fails with the reason known before it.
    #[test]
    fn a_host_without_a_backend_is_known_before_open() {
        use crate::{Lane, LaneOptions};
        let mac = cfg!(all(target_arch = "aarch64", target_os = "macos"));
        assert_eq!(Lane::no_backend().is_none(), mac);
        if let Some(off) = Lane::no_backend() {
            let mut mem = vec![0u8; 64 << 10];
            // SAFETY: `mem` outlives the call; no backend maps it.
            let r = unsafe { Lane::open(mem.as_mut_ptr(), mem.len(), 1, LaneOptions::default()) };
            assert_eq!(r.err(), Some(off));
        }
    }

    #[test]
    fn errno_is_a_negative_linux_errno() {
        assert_eq!(Off::NotAarch64.errno(), -19);
        assert_eq!(Off::NoLse.errno(), -19);
        assert_eq!(Off::NoEntitlement.errno(), -1);
        assert_eq!(Off::NoKvm(String::new()).errno(), -19);
        assert_eq!(Off::VmTaken.errno(), -16);
        assert_eq!(Off::NoLaneKernel.errno(), -38);
        assert_eq!(Off::NotShared.errno(), -22);
        assert_eq!(Off::IsaMasked.errno(), -95);
        assert_eq!(Off::Failed(String::new()).errno(), -5);
    }
}
