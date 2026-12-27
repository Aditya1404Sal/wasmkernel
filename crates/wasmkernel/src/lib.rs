// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The unkernel kernel (Linux as one wasm module) on wasmtime.

mod api;
mod block;
mod chanloop;
#[cfg(test)]
mod chansnaptest;
mod clock;
#[cfg(test)]
mod cmdtest;
mod commands;
mod console;
mod cpu;
mod cycle;
mod devices;
mod disk;
mod engine;
mod entropy;
mod fetch;
#[cfg(target_os = "linux")]
mod ficlone;
mod forward;
mod fs;
mod fswork;
mod guestrun;
#[cfg(test)]
mod holdtest;
mod hostdir;
mod http;
mod images;
mod jit;
mod kernelset;
mod kpatch;
mod kwsparse;
#[cfg(test)]
mod lanetest;
mod limits;
mod load;
mod loopthread;
mod machine;
mod mem;
mod memfs;
mod mounts;
mod net;
mod netdirect;
mod netloop;
mod netpolicy;
mod netroutes;
mod netsni;
mod netstack;
#[cfg(test)]
mod nettest;
mod netwisp;
mod p9;
#[cfg(test)]
#[allow(dead_code)] // used by the 9p rule tests (Task 4)
mod p9test;
mod procinfo;
mod release;
#[cfg(test)]
mod resettest;
#[cfg(test)]
mod restoretest;
mod shm;
#[cfg(test)]
mod shmtest;
mod smp;
#[cfg(test)]
mod smpsnaptest;
mod snapshot;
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
mod vsockapi;
mod vsockhost;
#[cfg(test)]
mod vsocktest;
mod wasi;
mod wasiexec;
mod wasiprog;
#[cfg(test)]
mod wasitest;
mod ws;

pub use api::{
    AttachOptions, CancelToken, Command, ConnectOptions, Forward, GuestStream, Machine, Process,
    Pty, PtyOptions, StartError, StartErrorKind, StreamReader, StreamWriter, WeakMachine,
};
pub use block::MAX_DISKS;
pub use commands::{
    CommandCode, CommandContext, CommandError, CommandExit, CommandFailure, CommandHandler,
    CommandInput, CommandOptions, CommandOutput, CommandSpec, Ttys,
};
pub use console::{Control, Exit, SyncEnd};
pub use engine::default_cache_dir;
pub use fetch::{
    FetchBody, FetchCode, FetchError, FetchRequest, FetchResponse, HTTP_MAX_HEADER_BYTES,
    ResponseBody, fetch_over,
};
#[cfg(target_os = "linux")]
pub use ficlone::ficlone;
pub use fs::{
    Errno, FileCaps, FileKind, Fs, FsAttr, FsDirEntry, FsError, FsFile, FsOpenFlags, FsSetAttr,
    FsStatFs,
};
pub use hostdir::HostDir;
pub use images::is_name;
pub use jit::JitTuning;
pub use kernelset::{Download, KernelSet, KernelSetError, PinnedFile, PinnedSet, SET_Q, SET_R};
pub use limits::ChannelLimits;
pub use machine::{
    CpuEngine, DataArg, DiskArg, Distro, Initrd, Options, Swap, disk_of, precompile, run,
};
pub use memfs::{ChangeKind, ListenerId, MemChange, MemFs, RmOptions};
pub use mounts::{
    Mount, MountCode, MountError, MountOptions, MountSpec, MountStats, normalize_mount_path,
};
pub use net::{Net, NetBackendKind};
pub use netdirect::{Resolve, set_resolver};
pub use netpolicy::{Kind, Policy, Range};
pub use netroutes::{FetchRoute, RouteBody, RouteHandler, RouteRequest, RouteResponse};
pub use netsni::{
    NamePolicy, PolicyFn, PolicyInfo, SniffProtocol, Sniffed, Transport, Verdict, sniff_http,
    sniff_tls,
};
pub use netstack::LookupError;
pub use procinfo::{process_rss_bytes, process_thread_count};
pub use shm::{Shm, ShmClose, ShmCode, ShmError, ShmFile, ShmInfo, ShmOrigin, ShmStats};
pub use snapshot::{DiskState, HoldDecision, Snapshot, SnapshotError, SnapshotOptions, TtySession};
pub use tty::{End, Output, SessionCode, SessionError, Size, Stage, User};
pub use vsock::{ForwardSpec, Vsock};
pub use vsockapi::{VsockClose, VsockListener, VsockStats, VsockStream};
pub use vsockhost::{VsockCode, VsockError};
pub use wasiexec::{WasiOptions, WasiServer, WasiStats};
pub use wasmkernel_lane::RingMode;
pub use ws::{
    GuestWebSocket, WebSocketClose, WebSocketCode, WebSocketError, WebSocketOptions, WsMessage,
};
