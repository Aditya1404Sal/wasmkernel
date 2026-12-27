// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The wasmkernel sandbox service as a library, so the binary and the integration tests share it.

pub mod archive;
pub mod auth;
pub mod b64;
pub mod bases;
pub mod caller;
pub mod cgroup;
pub mod clock;
pub mod config;
#[cfg(target_os = "linux")]
pub mod confine;
pub mod doh;
pub mod egress;
pub mod egress_table;
pub mod guest_http;
pub mod hosts;
pub mod http;
pub mod idempotency;
pub mod internal;
pub mod jwks;
pub mod lifetime;
pub mod local;
pub mod machines;
pub mod names;
pub mod profiles;
pub mod registry;
pub mod remote;
pub mod service;
pub mod settings;
pub mod supervisor;
#[doc(hidden)]
pub mod testing;
pub mod testsigner;
pub mod tls;
pub mod token;
pub mod uids;
pub mod usage;
pub mod worker;
