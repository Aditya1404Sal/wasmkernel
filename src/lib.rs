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
#[allow(dead_code)] // used by the channel thread and the embedding API
mod limits;
mod load;
mod machine;
mod mem;
mod net;
mod netdirect;
mod netloop;
mod netpolicy;
mod netstack;
#[cfg(test)]
mod nettest;
mod netwisp;
mod release;
#[allow(dead_code)] // used by the channel thread and the embedding API
mod stream;
mod tasks;
#[cfg(test)]
mod testdir;
#[cfg(test)]
mod testhttp;
#[cfg(test)]
mod testwisp;
mod tmpfile;
#[allow(dead_code)] // used by the kwvsock imports and the channel thread
mod vsock;
#[allow(dead_code)] // used by the channel thread and the embedding API
mod vsockhost;
#[cfg(test)]
mod vsocktest;
mod wasi;

pub use block::MAX_DISKS;
pub use console::{Control, Exit, SyncEnd};
pub use images::is_name;
pub use jit::JitTuning;
pub use machine::{DataArg, DiskArg, Distro, Initrd, Options, disk_of, run};
pub use net::{Net, NetBackendKind};
pub use netpolicy::{Kind, Policy, Range};
