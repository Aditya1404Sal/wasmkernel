// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The native lane: guest user code on the real CPU in a hardware VM.
#![deny(unsafe_op_in_unsafe_fn)]

#[allow(
    dead_code,
    reason = "the engine calls the vCPU's own setters, which report errors; Task 7 reads the ID registers"
)]
mod backend;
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
mod guestmem;
#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
#[doc(hidden)]
pub mod hvf;
#[allow(dead_code, reason = "the ring fields serve plan Task 14")]
mod layout;
mod off;
#[allow(dead_code, reason = "check mode (plan Task 7) compares the whole tree")]
mod shadow;
#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
mod stub;
#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
mod time;
#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
mod vcpu;
#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
mod vm;

pub use engine::{Kicker, Lane, LaneCpu, LaneOptions, RUN_FATAL, RingMode, Stats};
pub use off::Off;

/// Hypervisor.framework allows one VM per process: every unit test that makes one holds this.
#[cfg(all(test, target_arch = "aarch64", target_os = "macos"))]
pub(crate) static VM_LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());
