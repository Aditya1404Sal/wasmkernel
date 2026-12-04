// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The unkernel kernel (Linux as one wasm module) on wasmtime.

mod api;
mod block;
mod chanloop;
mod console;
mod cpu;
mod devices;
mod disk;
mod engine;
mod http;
mod images;
mod jit;
mod kwsparse;
mod limits;
mod load;
mod loopthread;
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
#[allow(dead_code)] // used by the channel loop and the embedding API (Task 9)
mod tty;
#[cfg(test)]
mod ttytest;
mod vsock;
#[allow(dead_code)] // its connections are used by the embedding API (Task 9)
mod vsockhost;
#[cfg(test)]
mod vsocktest;
mod wasi;

pub use api::Machine;
pub use block::MAX_DISKS;
pub use console::{Control, Exit, SyncEnd};
pub use images::is_name;
pub use jit::JitTuning;
pub use limits::ChannelLimits;
pub use machine::{DataArg, DiskArg, Distro, Initrd, Options, disk_of, run};
pub use net::{Net, NetBackendKind};
pub use netpolicy::{Kind, Policy, Range};
pub use vsock::{ForwardSpec, Vsock};
