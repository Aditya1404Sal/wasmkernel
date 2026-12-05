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
mod forward;
mod fs;
#[allow(dead_code)] // used by the channel loop (Task 6)
mod fswork;
mod hostdir;
mod http;
mod images;
mod jit;
mod kwsparse;
mod limits;
mod load;
mod loopthread;
mod machine;
mod mem;
mod memfs;
mod net;
mod netdirect;
mod netloop;
mod netpolicy;
mod netstack;
#[cfg(test)]
mod nettest;
mod netwisp;
#[allow(dead_code)] // used by the channel loop (Task 6)
mod p9;
#[cfg(test)]
#[allow(dead_code)] // used by the 9p rule tests (Task 4)
mod p9test;
mod release;
mod stream;
mod tasks;
#[cfg(test)]
mod testdir;
#[cfg(test)]
mod testhttp;
#[cfg(test)]
mod testwisp;
mod tmpfile;
mod tty;
#[cfg(test)]
mod ttytest;
mod vsock;
mod vsockhost;
#[cfg(test)]
mod vsocktest;
mod wasi;

pub use api::{
    AttachOptions, CancelToken, Command, ConnectOptions, Forward, GuestStream, Machine, Process,
    Pty, PtyOptions, StreamReader, StreamWriter,
};
pub use block::MAX_DISKS;
pub use console::{Control, Exit, SyncEnd};
pub use fs::{
    Errno, FileCaps, FileKind, Fs, FsAttr, FsDirEntry, FsError, FsFile, FsOpenFlags, FsSetAttr,
    FsStatFs,
};
pub use hostdir::HostDir;
pub use images::is_name;
pub use jit::JitTuning;
pub use limits::ChannelLimits;
pub use machine::{DataArg, DiskArg, Distro, Initrd, Options, disk_of, run};
pub use memfs::{ChangeKind, ListenerId, MemChange, MemFs, RmOptions};
pub use net::{Net, NetBackendKind};
pub use netpolicy::{Kind, Policy, Range};
pub use tty::{End, Output, SessionCode, SessionError, Size, Stage, User};
pub use vsock::{ForwardSpec, Vsock};
