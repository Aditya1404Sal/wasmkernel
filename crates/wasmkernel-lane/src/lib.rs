// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The native lane: guest user code on the real CPU in a hardware VM.
#![deny(unsafe_op_in_unsafe_fn)]

#[allow(dead_code, reason = "only tests call the backend until an engine does")]
mod backend;
pub mod contract;
#[allow(dead_code, reason = "only tests decode exits until an engine does")]
mod exits;
#[allow(dead_code, reason = "only tests read memory until an engine does")]
mod guestmem;
#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
#[doc(hidden)]
pub mod hvf;
#[allow(dead_code, reason = "only tests read the layout until an engine does")]
mod layout;
mod off;
#[allow(dead_code, reason = "only tests build shadows until an engine does")]
mod shadow;

pub use off::Off;

/// Hypervisor.framework allows one VM per process: every unit test that makes one holds this.
#[cfg(all(test, target_arch = "aarch64", target_os = "macos"))]
pub(crate) static VM_LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());
