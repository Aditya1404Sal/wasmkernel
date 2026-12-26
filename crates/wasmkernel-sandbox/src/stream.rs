// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! A byte stream to a TCP port in the guest (`Sandbox::connect`), its errors, and the activity it
//! counts as: while it is open the sandbox does not idle.

use std::fmt;
use std::io::{self, Read, Write};
use std::sync::Arc;
use std::time::{Duration, Instant};

use wasmkernel::{ConnectOptions, GuestStream, Machine, SessionCode, SessionError};

use crate::command::{Place, session_failed};
use crate::error::Error;
use crate::slot::Slot;

/// The start of kwtty's ERROR when the guest's own TCP connect gave up.
const GUEST_TIMED_OUT: &str = "kwtty: ETIMEDOUT:";

/// Connects to TCP `port` on the guest's 127.0.0.1 through kwtty; no host port is opened.
pub(crate) fn connect(
    at: &Place<'_>,
    port: u16,
    timeout: Duration,
) -> Result<SandboxStream, Error> {
    let opts = ConnectOptions {
        timeout,
        ..ConnectOptions::default()
    };
    let (open, machine) = count(at)?;
    let started = Instant::now();
    match machine.connect(port, &opts) {
        Ok(stream) => Ok(SandboxStream { stream, open }),
        Err(e) => {
            let own = own_failure(port, timeout, started.elapsed(), &e);
            match (own, session_failed(&machine, e)) {
                (Some(own), Error::Other(_)) => Err(own),
                (_, failed) => Err(failed),
            }
        }
    }
}

/// The stream counted in its sandbox's slot, and the machine to connect to; while an op holds
/// it, once the op ends, in the sandbox its name then finds (as `Inner::admit` does).
fn count(at: &Place<'_>) -> Result<(Open, Machine), Error> {
    let mut slot = at.slot.clone();
    loop {
        if let Some(machine) = slot.open_stream() {
            return Ok((Open(slot), machine));
        }
        slot = at.owner.inner.running(&at.owner.state, slot.name())?.0;
    }
}

/// One stream counted in its slot; the drop gives it back.
struct Open(Arc<Slot>);

impl Drop for Open {
    fn drop(&mut self) {
        self.0.close_stream();
    }
}

/// A failure of the connect itself: nothing listens, or it did not finish. None for the rest,
/// which map as other session errors do.
fn own_failure(port: u16, timeout: Duration, waited: Duration, e: &SessionError) -> Option<Error> {
    match e.code {
        SessionCode::Econnrefused => Some(Error::ConnectRefused(port)),
        // The host's bound on the open, which covers the guest's TCP connect too.
        SessionCode::Etimedout => Some(Error::ConnectTimedOut(port, timeout)),
        // kwtty's own bound on the guest's TCP connect, when `timeout` is longer.
        SessionCode::Eremote if e.message.starts_with(GUEST_TIMED_OUT) => {
            let waited = Duration::from_millis(waited.as_millis() as u64);
            Some(Error::ConnectTimedOut(port, waited))
        }
        _ => None,
    }
}

/// A byte stream to a TCP port in the guest, from `Sandbox::connect`; its drop closes it. Each
/// read and write is a use, and while it is open the sandbox is not suspended or stopped as idle.
pub struct SandboxStream {
    /// First, so the drop closes the stream before the slot counts it gone.
    stream: GuestStream,
    open: Open,
}

impl SandboxStream {
    /// A read that waits longer than `d` fails with `TimedOut`; None waits without end.
    pub fn set_read_timeout(&self, d: Option<Duration>) -> io::Result<()> {
        self.stream.set_read_timeout(d)
    }

    /// A write that waits longer than `d` for room fails with `TimedOut`; None waits without end.
    pub fn set_write_timeout(&self, d: Option<Duration>) -> io::Result<()> {
        self.stream.set_write_timeout(d)
    }
}

impl Read for SandboxStream {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        let read = self.stream.read(buf);
        self.open.0.touch();
        read
    }
}

impl Write for SandboxStream {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        let written = self.stream.write(buf);
        self.open.0.touch();
        written
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

impl fmt::Debug for SandboxStream {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SandboxStream")
            .field("port", &self.stream.port())
            .finish_non_exhaustive()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn error(code: SessionCode, message: &str) -> SessionError {
        SessionError {
            code,
            message: message.into(),
            stage: None,
            guest_code: None,
        }
    }

    #[test]
    fn each_connect_failure_maps_to_one_error() {
        let secs = Duration::from_secs;
        let own =
            |e: SessionError| own_failure(8090, secs(30), Duration::from_micros(10_010_456), &e);
        let refused = "kwtty: ECONNREFUSED: connect to 127.0.0.1:8090: Connection refused";
        assert_eq!(
            own(error(SessionCode::Econnrefused, refused)),
            Some(Error::ConnectRefused(8090))
        );
        let open = "kwtty: no terminal server on vsock port 1022 within 30000 ms";
        assert_eq!(
            own(error(SessionCode::Etimedout, open)),
            Some(Error::ConnectTimedOut(8090, secs(30)))
        );
        let guest = "kwtty: ETIMEDOUT: connect to 127.0.0.1:8090: Operation timed out";
        assert_eq!(
            own(error(SessionCode::Eremote, guest)),
            Some(Error::ConnectTimedOut(8090, Duration::from_millis(10_010)))
        );
        assert_eq!(own(error(SessionCode::Eremote, "kwtty: EACCES: x")), None);
        assert_eq!(own(error(SessionCode::Econnaborted, "gone")), None);
    }
}
