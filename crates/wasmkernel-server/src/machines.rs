// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The boundary between the service and what runs its sandboxes. The service keeps the
//! registry, the caps, the admissions, the usage records, the expiry and the race checks; a
//! `Machines` runs each sandbox call, in this process (`LocalMachines`) or on another host. Every
//! method blocks.

use std::time::Duration;

use wasmkernel_sandbox::StateView;

use crate::config::Network;
use crate::guest_http::{HttpAnswer, HttpCall};
use crate::profiles::ProfileKey;
use crate::service::{RunRequest, RunResult, ServiceError};

/// Where a sandbox runs: its host, its profile, its owner's key (`Caller::owner_key`) and the
/// entry's plan id.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Place {
    pub host: String,
    pub profile: ProfileKey,
    pub owner_key: String,
    pub plan: String,
}

/// What a create's start found under its name.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Started {
    Fresh,
    /// A saved state with no entry. Its restored machine was closed; the state stays.
    Leftover,
}

/// The sandbox calls. `kept` is the entry's flag: a kept sandbox whose machine ended before the
/// call is restored from its last save, and one whose machine ends during the call answers
/// `Busy`; a temporary one whose machine ended, and a kept one with nothing saved, answer
/// `ServiceError::Ended`. `NewBoot` means the call did not run.
pub trait Machines: Send + Sync {
    /// The id of the host's process, new at each start.
    fn boot_id(&self, host: &str) -> Result<String, ServiceError>;

    /// The host a create goes to.
    fn new_host(&self) -> String;

    /// Every host; each is sent every owner's egress.
    fn hosts(&self) -> Vec<String>;

    /// Tells the process `boot_id` on `host` that the service has synced it; a process with
    /// another boot id refuses with `NewBoot`.
    fn synced(&self, host: &str, boot_id: &str) -> Result<(), ServiceError>;

    /// Starts `name` fresh.
    fn start(&self, at: &Place, name: &str) -> Result<Started, ServiceError>;

    /// One command, under `limit`; never run twice.
    fn run(
        &self,
        at: &Place,
        name: &str,
        kept: bool,
        req: RunRequest,
        limit: Duration,
    ) -> Result<RunResult, ServiceError>;

    fn write_file(
        &self,
        at: &Place,
        name: &str,
        kept: bool,
        path: &str,
        bytes: &[u8],
    ) -> Result<(), ServiceError>;

    fn read_file(
        &self,
        at: &Place,
        name: &str,
        kept: bool,
        path: &str,
    ) -> Result<Vec<u8>, ServiceError>;

    /// A new sandbox `child` branched from `name` now.
    fn fork(&self, at: &Place, name: &str, kept: bool, child: &str) -> Result<(), ServiceError>;

    /// Saves `name`: the saved bytes.
    fn save(&self, at: &Place, name: &str, kept: bool) -> Result<u64, ServiceError>;

    fn http(
        &self,
        at: &Place,
        name: &str,
        kept: bool,
        call: HttpCall,
    ) -> Result<HttpAnswer, ServiceError>;

    /// Unpacks a normalized `tar` at `path` under `limit`: its regular files and their bytes.
    #[allow(clippy::too_many_arguments)]
    fn put_archive(
        &self,
        at: &Place,
        name: &str,
        kept: bool,
        path: &str,
        tar: &[u8],
        as_root: bool,
        limit: Duration,
    ) -> Result<(u32, u64), ServiceError>;

    /// A tar of `path`, packed under `limit`, and its entries, counted here.
    fn get_archive(
        &self,
        at: &Place,
        name: &str,
        kept: bool,
        path: &str,
        limit: Duration,
    ) -> Result<(Vec<u8>, u32), ServiceError>;

    /// Ends the machine of `name` and removes its saved state; a missing one is fine.
    fn end(&self, at: &Place, name: &str) -> Result<(), ServiceError>;

    /// The state of each of `names`; it opens no profile.
    fn states(&self, at: &Place, names: &[String]) -> Vec<StateView>;

    /// What the saved state of `name` takes on the host; a size that cannot be measured is an
    /// error, never 0.
    fn kept_bytes(&self, at: &Place, name: &str) -> Result<u64, ServiceError>;

    /// The network and the hosts the guests of `owner_key` may reach besides the mirrors.
    fn set_egress(
        &self,
        host: &str,
        owner_key: &str,
        network: Network,
        hosts: &[String],
    ) -> Result<(), ServiceError>;

    /// Shuts down what has had no live sandbox and no call for `older_than`.
    fn close_idle(&self, older_than: Duration);

    /// Saves each of the kept sandboxes `kept` whose machine runs.
    fn save_running_kept(&self, kept: &[(Place, String)]);

    /// Stops every machine; later calls answer `ServerFull`.
    fn shutdown(&self);
}
