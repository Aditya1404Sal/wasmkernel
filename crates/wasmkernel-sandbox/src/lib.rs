// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Named sandboxes on the wasmkernel machine: one checked config, kernel sets, egress rules.

#![forbid(unsafe_code)]

mod config;
mod egress;
mod error;
mod names;

pub use config::{Config, HostLimits, Idle, IdleAction, Kernels, MapShare, Sandboxes, Stats};
pub use egress::{Egress, EgressRequest};
pub use error::{Error, Limit};
pub use wasmkernel::{Download, KernelSet, PinnedSet, SET_P, Snapshot};
