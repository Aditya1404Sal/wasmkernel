// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The unkernel kernel (Linux as one wasm module) on wasmtime.

mod block;
mod console;
mod cpu;
mod devices;
mod disk;
mod engine;
mod http;
mod images;
mod jit;
mod kwsparse;
mod load;
mod machine;
mod mem;
#[allow(dead_code)] // used by the CPU thread and the network thread
mod net;
#[allow(dead_code)] // used by the network stack
mod netpolicy;
#[allow(dead_code)] // used by the network thread
mod netstack;
#[cfg(test)]
mod nettest;
mod release;
mod tasks;
#[cfg(test)]
mod testdir;
#[cfg(test)]
mod testhttp;
mod tmpfile;
mod wasi;

pub use block::MAX_DISKS;
pub use console::{Control, Exit, SyncEnd};
pub use images::is_name;
pub use machine::{DataArg, DiskArg, Distro, Initrd, Options, disk_of, run};
pub use netpolicy::{Kind, Policy, Range};
