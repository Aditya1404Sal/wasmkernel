// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The unkernel kernel (Linux as one wasm module) on wasmtime.

mod block;
mod console;
mod cpu;
mod devices;
mod disk;
mod engine;
mod jit;
mod load;
mod machine;
mod mem;
mod tasks;
#[cfg(test)]
mod testdir;
mod wasi;

pub use block::MAX_DISKS;
pub use console::{Control, Exit};
pub use machine::{DiskArg, Initrd, Options, run};
