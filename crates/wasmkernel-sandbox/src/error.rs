// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The library's errors.

use std::fmt;
use std::time::Duration;

use wasmkernel::KernelSetError;

/// Which limit a call ran into.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[non_exhaustive]
pub enum Limit {
    Sandboxes,
    SandboxesPerOwner,
    SavedPerOwner,
    RunningPerSandbox,
    TimeLimit,
    MapCount,
}

/// Why a call failed. The first eleven are the WIT's cases.
#[derive(Debug, Clone, PartialEq, Eq)]
#[non_exhaustive]
pub enum Error {
    InvalidName(String),
    NoSuchSandbox,
    LimitReached(Limit),
    Busy(String),
    SandboxEnded(String),
    NoSavedState,
    RestoreFailed(String),
    NotSupported(String),
    FileError(String),
    FileTooLarge,
    OwnerClosed,
    Config(String),
    Kernel(KernelSetError),
    Other(String),
    /// Nothing listens on the guest's TCP port.
    ConnectRefused(u16),
    /// The connect to the guest's TCP port did not finish; the time it waited. kwtty caps a
    /// guest connect at about 10 s, so a longer timeout still ends at about 10 s.
    ConnectTimedOut(u16, Duration),
    /// `build_base` is off and the base folder has no base: the base's key.
    NoBase(String),
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::InvalidName(t) => write!(f, "invalid-name: {t}"),
            Error::NoSuchSandbox => f.write_str("no-such-sandbox"),
            Error::LimitReached(l) => write!(f, "limit-reached: {l}"),
            Error::Busy(t) => write!(f, "busy: {t}"),
            Error::SandboxEnded(t) => write!(f, "sandbox-ended: {t}"),
            Error::NoSavedState => f.write_str("no-saved-state"),
            Error::RestoreFailed(t) => write!(f, "restore-failed: {t}"),
            Error::NotSupported(t) => write!(f, "not-supported: {t}"),
            Error::FileError(t) => write!(f, "file-error: {t}"),
            Error::FileTooLarge => f.write_str("file-too-large"),
            Error::OwnerClosed => f.write_str("owner-closed"),
            Error::Config(t) => write!(f, "config: {t}"),
            Error::Kernel(e) => write!(f, "kernel: {e}"),
            Error::Other(t) => write!(f, "other: {t}"),
            Error::ConnectRefused(port) => write!(f, "nothing listens on port {port}"),
            Error::ConnectTimedOut(port, after) => {
                write!(f, "connecting to port {port} timed out after {after:?}")
            }
            Error::NoBase(_) => f.write_str("no-base: no base for this profile"),
        }
    }
}

impl fmt::Display for Limit {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let s = match self {
            Limit::Sandboxes => "sandboxes",
            Limit::SandboxesPerOwner => "sandboxes-per-owner",
            Limit::SavedPerOwner => "saved-per-owner",
            Limit::RunningPerSandbox => "running-per-sandbox",
            Limit::TimeLimit => "time-limit",
            Limit::MapCount => "map-count",
        };
        f.write_str(s)
    }
}

impl std::error::Error for Error {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Error::Kernel(e) => Some(e),
            _ => None,
        }
    }
}

impl std::error::Error for Limit {}

impl From<KernelSetError> for Error {
    fn from(e: KernelSetError) -> Error {
        Error::Kernel(e)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn display_is_the_kebab_case_then_the_text() {
        assert_eq!(
            Error::InvalidName("x".into()).to_string(),
            "invalid-name: x"
        );
        assert_eq!(Error::NoSuchSandbox.to_string(), "no-such-sandbox");
        assert_eq!(
            Error::LimitReached(Limit::TimeLimit).to_string(),
            "limit-reached: time-limit"
        );
        assert_eq!(Limit::MapCount.to_string(), "map-count");
        assert_eq!(Error::Config("cpus".into()).to_string(), "config: cpus");
        assert_eq!(
            Error::NoBase("0a1b".into()).to_string(),
            "no-base: no base for this profile"
        );
    }

    #[test]
    fn a_connect_error_names_the_port() {
        assert_eq!(
            Error::ConnectRefused(8081).to_string(),
            "nothing listens on port 8081"
        );
        assert_eq!(
            Error::ConnectTimedOut(8080, Duration::from_secs(5)).to_string(),
            "connecting to port 8080 timed out after 5s"
        );
    }
}
