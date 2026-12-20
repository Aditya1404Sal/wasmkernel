// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The native lane: guest user code on the real CPU in a hardware VM.
#![deny(unsafe_op_in_unsafe_fn)]

#[allow(
    dead_code,
    reason = "the engine calls the vCPU's own setters, which report errors; the probe reads ID registers through the feature-register API"
)]
mod backend;
#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
mod check;
#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
mod codegen;
pub mod contract;
mod engine;
#[cfg_attr(
    not(all(target_arch = "aarch64", target_os = "macos")),
    allow(dead_code, reason = "no backend on this host yet")
)]
mod exits;
#[cfg_attr(
    not(all(target_arch = "aarch64", target_os = "macos")),
    allow(dead_code, reason = "no backend on this host yet")
)]
mod features;
#[cfg_attr(
    not(all(target_arch = "aarch64", target_os = "macos")),
    allow(dead_code, reason = "no backend on this host yet")
)]
mod guestmem;
#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
#[doc(hidden)]
pub mod hvf;
#[cfg_attr(
    not(all(target_arch = "aarch64", target_os = "macos")),
    allow(dead_code, reason = "no backend on this host yet")
)]
mod layout;
mod off;
#[cfg_attr(
    not(all(target_arch = "aarch64", target_os = "macos")),
    allow(dead_code, reason = "no backend on this host yet")
)]
mod ring;
#[cfg_attr(
    not(all(target_arch = "aarch64", target_os = "macos")),
    allow(dead_code, reason = "no backend on this host yet")
)]
mod shadow;
#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
mod stub;
#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
mod time;
#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
mod vcpu;
#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
mod vm;
#[cfg(test)]
mod wall;

#[cfg(any(test, feature = "test-hooks"))]
pub use engine::VmFlushProbe;
pub use engine::{Kicker, Lane, LaneCpu, LaneOptions, RUN_FATAL, RingMode, Stats};
#[cfg(any(test, feature = "test-hooks"))]
pub use features::HostCpu;
pub use off::Off;

/// Hypervisor.framework allows one VM per process: every unit test that makes one holds this.
#[cfg(all(test, target_arch = "aarch64", target_os = "macos"))]
pub(crate) static VM_LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());
