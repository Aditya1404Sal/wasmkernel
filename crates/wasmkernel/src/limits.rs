// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The guest channel's bounds (design 5.14): the CLI's open preset and the library's closed one.

use crate::vsockhost::{HEADER, MAX_PAYLOAD};

const MIB: usize = 1024 * 1024;

/// Every bound of the guest channel; a count of 0 refuses everything it counts.
#[derive(Clone, Debug, PartialEq)]
pub struct ChannelLimits {
    /// The credit each vsock connection gives the guest, in bytes.
    pub vsock_buffer: u32,
    /// Connections that wait for `accept` on one listener.
    pub backlog: usize,
    /// Open connections of one host port.
    pub conns_per_listener: usize,
    /// Every vsock connection.
    pub conns: usize,
    /// Bytes queued for the guest.
    pub to_guest_queue: usize,
    /// Bytes copied from the guest and not handled yet.
    pub from_guest_queue: usize,
    /// Bytes per stream direction.
    pub pipe: usize,
    /// Bytes of stdout and of stderr, each.
    pub exec_output: usize,
    /// TCP connections per forward.
    pub forward_conns: usize,
    /// Host file systems exported to the guest at once.
    pub mounts: usize,
    /// Fids per mount (its one 9p session); past them ENFILE.
    pub p9_fids: usize,
    /// Files open at once per mount; past them EMFILE.
    pub p9_open_files: usize,
    /// Bytes of fid paths and cached directory listings per mount: past them the oldest listings
    /// are dropped (read again when needed) and a walk to a new fid answers ENFILE.
    pub p9_fid_bytes: usize,
    /// Host command runs at once; past them the guest process gets ERROR.
    pub commands_running: usize,
    /// Bytes of one run's arguments and environment together.
    pub command_args: usize,
}

/// Four of the kernel's largest packets.
pub(crate) const MIN_QUEUE: usize = 4 * (HEADER + MAX_PAYLOAD);
/// One largest kwtty frame fits beside what the parser holds.
pub(crate) const MIN_PIPE: usize = 2 * 65_536;

impl ChannelLimits {
    /// The CLI's: Node's value where it has one, else one that no ordinary use reaches.
    pub fn open() -> ChannelLimits {
        ChannelLimits {
            vsock_buffer: 262_144,
            backlog: 128,
            conns_per_listener: 1_024,
            conns: 1_024,
            to_guest_queue: 16 * MIB,
            from_guest_queue: 16 * MIB,
            pipe: 262_144,
            exec_output: 64 * MIB,
            forward_conns: 256,
            mounts: usize::MAX,
            p9_fids: usize::MAX,
            p9_open_files: usize::MAX,
            p9_fid_bytes: usize::MAX,
            commands_running: 256,
            command_args: 16 * MIB,
        }
    }

    /// The library's default, for a server that runs many machines.
    pub fn closed() -> ChannelLimits {
        ChannelLimits {
            vsock_buffer: 262_144,
            backlog: 16,
            conns_per_listener: 64,
            conns: 256,
            to_guest_queue: 4 * MIB,
            from_guest_queue: 4 * MIB,
            pipe: 262_144,
            exec_output: MIB,
            forward_conns: 64,
            mounts: 16,
            p9_fids: 1_048_576,
            p9_open_files: 1_024,
            p9_fid_bytes: 128 * MIB,
            commands_running: 16,
            command_args: 2 * MIB,
        }
    }

    /// The values the code can work with: the buffer as Node clamps it, the queues and pipes floored.
    pub(crate) fn clamped(&self) -> ChannelLimits {
        ChannelLimits {
            vsock_buffer: self.vsock_buffer.clamp(4_096, 0x7fff_ffff),
            to_guest_queue: self.to_guest_queue.max(MIN_QUEUE),
            from_guest_queue: self.from_guest_queue.max(MIN_QUEUE),
            pipe: self.pipe.max(MIN_PIPE),
            ..self.clone()
        }
    }
}

impl Default for ChannelLimits {
    fn default() -> ChannelLimits {
        ChannelLimits::closed()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_presets_hold_the_designs_values() {
        assert_eq!(
            ChannelLimits::open(),
            ChannelLimits {
                vsock_buffer: 262_144,
                backlog: 128,
                conns_per_listener: 1_024,
                conns: 1_024,
                to_guest_queue: 16 * MIB,
                from_guest_queue: 16 * MIB,
                pipe: 262_144,
                exec_output: 64 * MIB,
                forward_conns: 256,
                mounts: usize::MAX,
                p9_fids: usize::MAX,
                p9_open_files: usize::MAX,
                p9_fid_bytes: usize::MAX,
                commands_running: 256,
                command_args: 16 * MIB,
            }
        );
        assert_eq!(
            ChannelLimits::closed(),
            ChannelLimits {
                vsock_buffer: 262_144,
                backlog: 16,
                conns_per_listener: 64,
                conns: 256,
                to_guest_queue: 4 * MIB,
                from_guest_queue: 4 * MIB,
                pipe: 262_144,
                exec_output: MIB,
                forward_conns: 64,
                mounts: 16,
                p9_fids: 1_048_576,
                p9_open_files: 1_024,
                p9_fid_bytes: 128 * MIB,
                commands_running: 16,
                command_args: 2 * MIB,
            }
        );
        assert_eq!(ChannelLimits::default(), ChannelLimits::closed());
    }

    #[test]
    fn clamped_keeps_what_the_code_needs() {
        let small = ChannelLimits {
            vsock_buffer: 100,
            backlog: 0,
            conns_per_listener: 0,
            conns: 0,
            to_guest_queue: 0,
            from_guest_queue: 0,
            pipe: 1,
            exec_output: 0,
            forward_conns: 0,
            mounts: 0,
            p9_fids: 0,
            p9_open_files: 0,
            p9_fid_bytes: 0,
            commands_running: 0,
            command_args: 0,
        };
        assert_eq!(
            small.clamped(),
            ChannelLimits {
                vsock_buffer: 4_096,
                to_guest_queue: MIN_QUEUE,
                from_guest_queue: MIN_QUEUE,
                pipe: MIN_PIPE,
                ..small.clone()
            }
        );
        let big = ChannelLimits {
            vsock_buffer: u32::MAX,
            ..ChannelLimits::open()
        };
        assert_eq!(big.clamped().vsock_buffer, 0x7fff_ffff);
        assert_eq!(ChannelLimits::open().clamped(), ChannelLimits::open());
        assert_eq!(ChannelLimits::closed().clamped(), ChannelLimits::closed());
    }
}
