// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The unkernel kernel (Linux as one wasm module) on wasmtime.

#[allow(dead_code)] // used by the block imports
mod block;
mod console;
mod cpu;
mod devices;
#[allow(dead_code)] // used by the block imports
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

pub use console::{Control, Exit};
pub use machine::{Initrd, Options, run};
