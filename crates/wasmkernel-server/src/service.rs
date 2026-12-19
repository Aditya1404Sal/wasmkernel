// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The sandbox operations the HTTP API calls, each by (account, name). The registry maps a name
//! to its profile, and the account's owner in that profile runs the sandbox. Calls block.

use std::fmt;
use std::sync::Arc;
use std::time::{Duration, Instant, SystemTime};

use wasmkernel_sandbox::{
    Cmd, Error as LibError, Exit, Limit, Limits, Opened, Owner, Sandbox, State, StateView, Who,
};

use crate::clock::Clock;
use crate::config::{Account, Plan, ServerConfig};
use crate::egress::Refusals;
use crate::names;
use crate::profiles::{ProfileKey, Profiles};
use crate::registry::{Entry, Registry, Reservation};
use crate::settings::{self, Requested, SettingsError};

/// The library's cap on a file and on stdin (its default, which the profiles keep).
pub const MAX_FILE_BYTES: usize = 16 << 20;
/// A blocked host longer than a DNS name is cut to this.
const MAX_HOST_LEN: usize = 253;
/// Generated names tried before a create gives up.
const NAME_TRIES: usize = 8;
/// How long a call that restored a sandbox being deleted waits for that delete to end.
const DELETE_WAIT: Duration = Duration::from_secs(5);

/// Why an operation failed. Every text but `Internal`'s is for the agent and names no host path.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ServiceError {
    OverCap(SettingsError),
    OutOfRange(SettingsError),
    /// An unknown template, or one outside the plan.
    UnknownTemplate(SettingsError),
    BadName(String),
    /// Also for another account's sandbox.
    NotFound(String),
    NameTaken(String),
    Busy(String),
    Quota(String),
    ServerFull(String),
    /// The guest could not read or write a file: its own message.
    File(String),
    /// Anything else. The text is for the log and can name host paths: `Display` shows none of it.
    Internal(String),
}

impl fmt::Display for ServiceError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::OverCap(e) | Self::OutOfRange(e) | Self::UnknownTemplate(e) => e.fmt(f),
            Self::BadName(t)
            | Self::NotFound(t)
            | Self::NameTaken(t)
            | Self::Busy(t)
            | Self::Quota(t)
            | Self::ServerFull(t)
            | Self::File(t) => f.write_str(t),
            Self::Internal(_) => f.write_str("internal error"),
        }
    }
}

impl std::error::Error for ServiceError {}

impl From<SettingsError> for ServiceError {
    fn from(e: SettingsError) -> ServiceError {
        match e {
            SettingsError::OverCap { .. } => ServiceError::OverCap(e),
            SettingsError::OutOfRange { .. } => ServiceError::OutOfRange(e),
            SettingsError::UnknownTemplate(_) | SettingsError::TemplateNotInPlan(_) => {
                ServiceError::UnknownTemplate(e)
            }
        }
    }
}

fn not_found(name: &str) -> ServiceError {
    ServiceError::NotFound(format!("no sandbox {name}"))
}

/// A library error of a call on the sandbox `name`.
fn from_library(e: LibError, name: &str) -> ServiceError {
    match e {
        LibError::InvalidName(bad) => names::check(&bad).err().unwrap_or_else(|| not_found(name)),
        LibError::NoSuchSandbox => not_found(name),
        LibError::SandboxEnded(_) => ServiceError::NotFound(format!("sandbox {name} has ended")),
        LibError::Busy(why) => ServiceError::Busy(format!("sandbox {name} is busy: {why}")),
        LibError::LimitReached(Limit::RunningPerSandbox) => ServiceError::Busy(format!(
            "sandbox {name} runs as many commands at once as it may"
        )),
        LibError::LimitReached(Limit::SandboxesPerOwner) => {
            ServiceError::Quota("the account runs as many sandboxes of this kind as it may".into())
        }
        LibError::LimitReached(Limit::SavedPerOwner) => ServiceError::Quota(
            "the account has as many saved sandboxes of this kind as it may".into(),
        ),
        LibError::LimitReached(Limit::Sandboxes | Limit::MapCount) => {
            ServiceError::ServerFull("the server runs as many sandboxes as it can".into())
        }
        LibError::FileError(why) => ServiceError::File(why),
        LibError::FileTooLarge => ServiceError::File(format!(
            "a file or stdin is over the limit of {MAX_FILE_BYTES} bytes"
        )),
        other => ServiceError::Internal(format!("sandbox {name}: {other}")),
    }
}

/// One command.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct RunRequest {
    pub script: String,
    pub cwd: Option<String>,
    pub env: Vec<(String, String)>,
    pub stdin: Vec<u8>,
    /// The time limit in milliseconds; None is 60 s.
    pub timeout: Option<u64>,
    /// As the image's user `user`; root otherwise, so agents can install packages.
    pub as_user: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RunResult {
    pub exit: Exit,
    pub stdout: Vec<u8>,
    pub stderr: Vec<u8>,
    pub truncated: bool,
    pub duration: Duration,
    /// The hosts and ports the network refused while the command ran; port 0 is a refused name
    /// lookup.
    pub blocked: Vec<(String, u16)>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SandboxView {
    pub name: String,
    pub template: String,
    pub cpus: u32,
    pub memory_mib: u64,
    pub disk_mib: u32,
    pub idle_minutes: u32,
    pub keep: bool,
    pub state: StateView,
    pub created_at: SystemTime,
    /// When a temporary sandbox goes unless it is used: its idle time after its last use, at
    /// most the plan's age after its creation. None when kept.
    pub expires_at: Option<SystemTime>,
}

/// What the account's sandboxes take now.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct Usage {
    /// Its sandboxes, kept ones too.
    pub live: u32,
    pub kept: u32,
    /// The kept sandboxes' saved files on the host.
    pub kept_bytes: u64,
    pub cpus: u32,
    pub memory_mib: u64,
    pub disk_mib: u64,
}

#[derive(Debug, Clone)]
pub struct AccountView {
    pub id: String,
    pub plan: Plan,
    pub usage: Usage,
}

pub struct Service {
    cfg: Arc<ServerConfig>,
    clock: Arc<dyn Clock>,
    refusals: Refusals,
    registry: Registry,
    profiles: Profiles,
}

/// A sandbox an operation found: its entry, the entry's id and a handle on the sandbox.
struct Found {
    id: u64,
    entry: Entry,
    sandbox: Sandbox,
}

impl Service {
    /// Loads `<state_dir>/registry.json`. One `Refusals` serves every profile.
    pub fn new(cfg: impl Into<Arc<ServerConfig>>, clock: Arc<dyn Clock>) -> Service {
        let cfg = cfg.into();
        let refusals = Refusals::new();
        let registry = Registry::load(cfg.state_dir.join("registry.json"));
        let profiles = Profiles::new(cfg.clone(), refusals.clone(), clock.clone());
        Service {
            cfg,
            clock,
            refusals,
            registry,
            profiles,
        }
    }

    /// The config the service runs on.
    pub fn config(&self) -> &Arc<ServerConfig> {
        &self.cfg
    }

    fn plan(&self, account: &Account) -> Result<&Plan, ServiceError> {
        self.cfg
            .plan_of(account)
            .ok_or_else(|| ServiceError::Internal(format!("account {} names no plan", account.id)))
    }

    /// A new sandbox with the granted settings; the name asked for, else a generated one. Only a
    /// fresh start is a new sandbox: a leftover saved state of the name is registered as kept,
    /// never deleted, and the create answers `NameTaken`.
    pub fn create(&self, account: &Account, req: Requested) -> Result<SandboxView, ServiceError> {
        let plan = self.plan(account)?;
        let granted = settings::grant(&req, plan, &self.cfg.templates)?;
        let key = ProfileKey::new(&granted, &self.cfg.kernel_set);
        let mut reservation = self.reserve(&account.id, req.name.as_deref())?;
        let name = reservation.name().to_string();
        let now = self.clock.now();
        let mut entry = Entry {
            account: account.id.clone(),
            name: name.clone(),
            profile: key.clone(),
            kept: granted.keep,
            created_at: now,
            last_used: now,
            idle: granted.idle,
        };
        let started = self.with_owner(&key, &account.id, &name, |owner| start_fresh(owner, &name));
        let sandbox = match started? {
            Started::Fresh(sandbox) => sandbox,
            Started::Leftover => {
                entry.kept = true;
                reservation.commit(entry)?;
                eprintln!(
                    "wasmkernel-server: warning: account {} had a saved sandbox {name} with no \
                     registry entry; it is registered as kept",
                    account.id
                );
                return Err(ServiceError::NameTaken(format!(
                    "a kept sandbox named {name} already exists"
                )));
            }
        };
        if granted.keep
            && let Err(e) = sandbox.save()
        {
            self.discard(&key, &account.id, &name);
            return Err(from_library(e, &name));
        }
        self.commit(&mut reservation, &entry)?;
        Ok(self.view(entry, StateView::Running, plan))
    }

    /// Runs one command to its end or its time limit.
    pub fn run(
        &self,
        account: &Account,
        name: &str,
        req: RunRequest,
    ) -> Result<RunResult, ServiceError> {
        let limit = settings::time_limit(req.timeout, self.plan(account)?)?;
        let mut cmd = Cmd::new(req.script);
        if !req.as_user {
            cmd = cmd.root();
        }
        if let Some(cwd) = req.cwd {
            cmd = cmd.cwd(cwd);
        }
        for (key, value) in req.env {
            if !is_shell_name(&key) {
                return Err(ServiceError::BadName(format!(
                    "bad env name {key:?}: use [A-Za-z_][A-Za-z0-9_]*"
                )));
            }
            cmd = cmd.env(key, value);
        }
        if !req.stdin.is_empty() {
            cmd = cmd.stdin(req.stdin);
        }
        let found = self.find(account, name)?;
        // Wall time, as the policy stamps each refusal.
        let mark = SystemTime::now();
        let started = Instant::now();
        let out = found.sandbox.run(cmd, Limits::time(limit));
        let duration = started.elapsed();
        let out = out.map_err(|e| self.failed(account, &found, e))?;
        self.used(account, &found);
        let blocked = self
            .refusals
            .since(&account.id, name, mark)
            .into_iter()
            .map(|(host, port)| (cut(host), port))
            .collect();
        Ok(RunResult {
            exit: out.exit,
            stdout: out.stdout,
            stderr: out.stderr,
            truncated: out.truncated,
            duration,
            blocked,
        })
    }

    /// Writes `bytes` to `path` as root; the bytes written.
    pub fn write_file(
        &self,
        account: &Account,
        name: &str,
        path: &str,
        bytes: Vec<u8>,
    ) -> Result<u64, ServiceError> {
        let found = self.find(account, name)?;
        found
            .sandbox
            .write_file(path, &bytes, Who::Root)
            .map_err(|e| self.failed(account, &found, e))?;
        self.used(account, &found);
        Ok(bytes.len() as u64)
    }

    /// Reads `path` as root.
    pub fn read_file(
        &self,
        account: &Account,
        name: &str,
        path: &str,
    ) -> Result<Vec<u8>, ServiceError> {
        let found = self.find(account, name)?;
        let bytes = found
            .sandbox
            .read_file(path, Who::Root)
            .map_err(|e| self.failed(account, &found, e))?;
        self.used(account, &found);
        Ok(bytes)
    }

    /// A new temporary sandbox in the same profile, branched from `name` now.
    pub fn fork(
        &self,
        account: &Account,
        name: &str,
        new_name: Option<String>,
    ) -> Result<SandboxView, ServiceError> {
        if let Some(n) = &new_name {
            names::check(n)?;
        }
        let plan = self.plan(account)?;
        let found = self.find(account, name)?;
        let mut reservation = self.reserve(&account.id, new_name.as_deref())?;
        let child = reservation.name().to_string();
        if let Err(e) = found.sandbox.fork(&child) {
            // The library refuses a child name that is open or has a saved state with `Busy`
            // naming the child; that is a taken name, not a busy parent.
            return Err(match e {
                LibError::Busy(why)
                    if why == format!("{child} is open")
                        || why == format!("{child} has a saved state") =>
                {
                    ServiceError::NameTaken(format!("a sandbox named {child} already exists"))
                }
                e => self.failed(account, &found, e),
            });
        }
        self.used(account, &found);
        let now = self.clock.now();
        let entry = Entry {
            account: account.id.clone(),
            name: child,
            profile: found.entry.profile.clone(),
            kept: false,
            created_at: now,
            last_used: now,
            idle: found.entry.idle,
        };
        self.commit(&mut reservation, &entry)?;
        Ok(self.view(entry, StateView::Running, plan))
    }

    /// Saves the sandbox and marks it kept; the saved bytes on the host.
    pub fn keep(&self, account: &Account, name: &str) -> Result<u64, ServiceError> {
        let found = self.find(account, name)?;
        let snapshot = found
            .sandbox
            .save()
            .map_err(|e| self.failed(account, &found, e))?;
        self.used(account, &found);
        let disk = self.saved_disk_bytes(&found.entry);
        self.registry.set_kept(&account.id, name, found.id, true)?;
        Ok(snapshot + disk)
    }

    /// Ends the sandbox, kept or not: its machine, its saved state and its entry.
    pub fn delete(&self, account: &Account, name: &str) -> Result<(), ServiceError> {
        self.remove(&account.id, name, None)?
            .then_some(())
            .ok_or_else(|| not_found(name))
    }

    /// The account's sandboxes by name.
    pub fn list(&self, account: &Account) -> Result<Vec<SandboxView>, ServiceError> {
        let plan = self.plan(account)?;
        let entries = self.registry.of(&account.id);
        let states = self.states(&account.id, &entries);
        Ok(entries
            .into_iter()
            .zip(states)
            .map(|(entry, state)| self.view(entry, state, plan))
            .collect())
    }

    pub fn show(&self, account: &Account, name: &str) -> Result<SandboxView, ServiceError> {
        let plan = self.plan(account)?;
        let (_, entry) = self
            .registry
            .get(&account.id, name)
            .ok_or_else(|| not_found(name))?;
        let state = self.states(&account.id, std::slice::from_ref(&entry))[0];
        Ok(self.view(entry, state, plan))
    }

    /// The account's plan and what its sandboxes take.
    pub fn account_view(&self, account: &Account) -> Result<AccountView, ServiceError> {
        let plan = self.plan(account)?.clone();
        let mut usage = Usage::default();
        for entry in self.registry.of(&account.id) {
            usage.live += 1;
            usage.cpus += entry.profile.cpus;
            usage.memory_mib += entry.profile.memory_mib;
            usage.disk_mib += u64::from(entry.profile.disk_mib);
            if entry.kept {
                usage.kept += 1;
                usage.kept_bytes += self.saved_bytes(&entry)?;
            }
        }
        Ok(AccountView {
            id: account.id.clone(),
            plan,
            usage,
        })
    }

    /// Holds the name asked for (checked), or a generated one.
    fn reserve(&self, account: &str, asked: Option<&str>) -> Result<Reservation<'_>, ServiceError> {
        if let Some(name) = asked {
            names::check(name)?;
            return self.registry.reserve(account, name);
        }
        for _ in 0..NAME_TRIES {
            match self.registry.reserve(account, &names::generate()) {
                Err(ServiceError::NameTaken(_)) => continue,
                other => return other,
            }
        }
        Err(ServiceError::Internal(format!(
            "{NAME_TRIES} generated names were all taken"
        )))
    }

    /// Commits a started sandbox's entry; a failed commit discards the sandbox while its name is
    /// still held.
    fn commit(&self, reservation: &mut Reservation<'_>, entry: &Entry) -> Result<(), ServiceError> {
        if let Err(e) = reservation.commit(entry.clone()) {
            self.discard(&entry.profile, &entry.account, &entry.name);
            return Err(e);
        }
        Ok(())
    }

    /// Runs `f` with the account's owner in profile `key`; again with a new owner when the profile
    /// closed under the first (`close_idle` shuts only a profile with no live sandbox).
    fn with_owner<T>(
        &self,
        key: &ProfileKey,
        account: &str,
        name: &str,
        mut f: impl FnMut(&Owner) -> Result<T, LibError>,
    ) -> Result<T, ServiceError> {
        let mut tries = 0;
        loop {
            let owner = self.profiles.owner(key, account)?;
            match f(&owner) {
                Err(LibError::OwnerClosed) if tries < 2 => tries += 1,
                done => return done.map_err(|e| from_library(e, name)),
            }
        }
    }

    /// The entry of (account, name) and a handle on its sandbox. A live or suspended one is used
    /// as it is; one not live here (its profile was closed, or a kept one ended) is restored from
    /// its saved state. A temporary with nothing left of it goes: `NotFound`.
    fn find(&self, account: &Account, name: &str) -> Result<Found, ServiceError> {
        let (id, entry) = self
            .registry
            .get(&account.id, name)
            .ok_or_else(|| not_found(name))?;
        let found = self.with_owner(&entry.profile, &account.id, name, |owner| {
            let handle = owner.named(name);
            match handle.state() {
                Ok(State::Ended(_)) if !entry.kept => Ok(None),
                Ok(State::Ended(_)) | Err(LibError::NoSuchSandbox) => owner.open(name).map(Some),
                Ok(_) => Ok(Some(handle)),
                Err(e) => Err(e),
            }
        })?;
        let ended = || {
            let _ = self.remove(&account.id, name, Some(id));
            ServiceError::NotFound(format!("sandbox {name} has ended"))
        };
        let Some(sandbox) = found else {
            return Err(ended());
        };
        if !self.registry.current(&account.id, name, id) {
            // Deleted while this call restored it: what it started goes, under a hold on the
            // name, so no create of the name can take this machine meanwhile. A create that
            // holds the name already closes a machine it finds.
            if sandbox.opened().is_some()
                && let Some(_hold) =
                    self.registry
                        .reserve_after_delete(&account.id, name, DELETE_WAIT)
            {
                let _ = sandbox.close();
            }
            return Err(not_found(name));
        }
        if sandbox.opened() == Some(Opened::Fresh) {
            // A new machine from the base is not the sandbox the entry names; the removal
            // closes it.
            return Err(ended());
        }
        Ok(Found { id, entry, sandbox })
    }

    fn used(&self, account: &Account, found: &Found) {
        let now = self.clock.now();
        self.registry
            .touch(&account.id, &found.entry.name, found.id, now);
    }

    /// The error of a call on a found sandbox; a temporary one whose machine ended goes.
    fn failed(&self, account: &Account, found: &Found, e: LibError) -> ServiceError {
        let name = &found.entry.name;
        if matches!(e, LibError::SandboxEnded(_)) && !found.entry.kept {
            let _ = self.remove(&account.id, name, Some(found.id));
        }
        from_library(e, name)
    }

    /// The end of a sandbox: its machine, its saved state, its blocked-host log, then its entry.
    /// False when there was no entry (or another delete has it).
    fn remove(&self, account: &str, name: &str, id: Option<u64>) -> Result<bool, ServiceError> {
        let Some((id, entry)) = self.registry.begin_delete(account, name, id) else {
            return Ok(false);
        };
        let ended = self.with_owner(&entry.profile, account, name, |owner| {
            match owner.named(name).close() {
                Ok(()) | Err(LibError::NoSuchSandbox) => {}
                Err(e) => return Err(e),
            }
            match owner.delete_saved(name) {
                Ok(()) | Err(LibError::NoSavedState) => Ok(()),
                Err(e) => Err(e),
            }
        });
        if let Err(e) = ended {
            self.registry.cancel_delete(account, name, id);
            return Err(e);
        }
        self.refusals.forget(account, name);
        self.registry.remove(account, name, id)?;
        Ok(true)
    }

    /// Removes what a create or fork started before its entry was committed.
    fn discard(&self, key: &ProfileKey, account: &str, name: &str) {
        let _ = self.with_owner(key, account, name, |owner| {
            let _ = owner.named(name).close();
            match owner.delete_saved(name) {
                Ok(()) | Err(LibError::NoSavedState) => Ok(()),
                Err(e) => Err(e),
            }
        });
        self.refusals.forget(account, name);
    }

    /// The state of each entry as the library has it, without opening a profile: one that is
    /// not open rests on disk.
    fn states(&self, account: &str, entries: &[Entry]) -> Vec<StateView> {
        let mut lists: Vec<(&ProfileKey, Option<Vec<wasmkernel_sandbox::Info>>)> = Vec::new();
        entries
            .iter()
            .map(|entry| {
                let at = match lists.iter().position(|(k, _)| **k == entry.profile) {
                    Some(at) => at,
                    None => {
                        let infos = self
                            .profiles
                            .peek(&entry.profile, account)
                            .and_then(|owner| owner.list().ok());
                        lists.push((&entry.profile, infos));
                        lists.len() - 1
                    }
                };
                match &lists[at].1 {
                    None => StateView::Suspended,
                    Some(infos) => infos.iter().find(|info| info.name == entry.name).map_or(
                        StateView::Ended,
                        |info| match info.state {
                            StateView::SavedOnly => StateView::Suspended,
                            other => other,
                        },
                    ),
                }
            })
            .collect()
    }

    fn view(&self, entry: Entry, state: StateView, plan: &Plan) -> SandboxView {
        let max_age = Duration::from_secs(plan.max_age_secs);
        let expires_at = match entry.kept {
            true => None,
            false => [
                entry.last_used.checked_add(entry.idle),
                entry.created_at.checked_add(max_age),
            ]
            .into_iter()
            .flatten()
            .min(),
        };
        SandboxView {
            idle_minutes: u32::try_from(entry.idle.as_secs() / 60).unwrap_or(u32::MAX),
            template: entry.profile.template,
            cpus: entry.profile.cpus,
            memory_mib: entry.profile.memory_mib,
            disk_mib: entry.profile.disk_mib,
            keep: entry.kept,
            state,
            created_at: entry.created_at,
            expires_at,
            name: entry.name,
        }
    }

    /// The allocated bytes of the saved data disk of `entry`; 0 without one.
    fn saved_disk_bytes(&self, entry: &Entry) -> u64 {
        // No public call gives them; the library's file hooks find the disk as a restore does.
        let save_dir = self.profiles.save_dir(&entry.profile);
        wasmkernel_sandbox::testing::saved_disk(&save_dir, &entry.account, &entry.name)
            .and_then(|disk| wasmkernel_sandbox::testing::allocated_bytes(&disk).ok())
            .unwrap_or(0)
    }

    /// The saved snapshot's size plus its data disk's allocated bytes.
    fn saved_bytes(&self, entry: &Entry) -> Result<u64, ServiceError> {
        let snapshot = self
            .with_owner(&entry.profile, &entry.account, &entry.name, |o| o.list())?
            .into_iter()
            .find(|info| info.name == entry.name)
            .and_then(|info| info.saved_bytes)
            .unwrap_or(0);
        Ok(snapshot + self.saved_disk_bytes(entry))
    }
}

/// What a create's start found under its name.
enum Started {
    Fresh(Sandbox),
    /// A saved state with no entry. Its restored machine was closed; the state stays on disk.
    Leftover,
}

/// Starts `name` fresh. A live machine under the name (a deleted or never-answered sandbox) is
/// closed without a save and the start is made again; a saved state is a leftover.
fn start_fresh(owner: &Owner, name: &str) -> Result<Started, LibError> {
    let close = |sandbox: &Sandbox| match sandbox.close() {
        Ok(()) | Err(LibError::NoSuchSandbox) => Ok(()),
        Err(e) => Err(e),
    };
    let sandbox = owner.open(name)?;
    match sandbox.opened() {
        Some(Opened::Fresh) => return Ok(Started::Fresh(sandbox)),
        Some(Opened::Restored) => {
            close(&sandbox)?;
            return Ok(Started::Leftover);
        }
        _ => close(&sandbox)?,
    }
    let again = owner.open(name)?;
    if again.opened() == Some(Opened::Fresh) {
        return Ok(Started::Fresh(again));
    }
    let _ = close(&again);
    Err(LibError::Other(format!(
        "{name} did not start fresh once a leftover machine was closed"
    )))
}

/// `[A-Za-z_][A-Za-z0-9_]*`, the library's rule for an env name.
fn is_shell_name(name: &str) -> bool {
    let mut bytes = name.bytes();
    bytes
        .next()
        .is_some_and(|b| b == b'_' || b.is_ascii_alphabetic())
        && bytes.all(|b| b == b'_' || b.is_ascii_alphanumeric())
}

/// A host as the guest named it, cut to the length of a DNS name.
fn cut(mut host: String) -> String {
    if host.len() > MAX_HOST_LEN {
        let mut end = MAX_HOST_LEN;
        while !host.is_char_boundary(end) {
            end -= 1;
        }
        host.truncate(end);
    }
    host
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::clock::ManualClock;
    use std::path::Path;

    fn service(tag: &str) -> (Service, ServerConfig) {
        let mut cfg = ServerConfig::load(Path::new(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/config.example.toml"
        )))
        .unwrap();
        cfg.state_dir =
            std::env::temp_dir().join(format!("wks-service-{}-{tag}", std::process::id()));
        let _ = std::fs::remove_dir_all(&cfg.state_dir);
        (
            Service::new(cfg.clone(), Arc::new(ManualClock::default())),
            cfg,
        )
    }

    #[test]
    fn settings_are_checked_before_anything_starts() {
        let (svc, cfg) = service("settings");
        let a = &cfg.accounts[0];
        let ask = |f: fn(&mut Requested)| {
            let mut r = Requested::default();
            f(&mut r);
            svc.create(a, r).unwrap_err()
        };
        let e = ask(|r| r.cpus = Some(8));
        assert!(matches!(&e, ServiceError::OverCap(_)), "{e:?}");
        assert_eq!(e.to_string(), "cpus 8 is over the plan's cap of 4");
        assert!(matches!(
            ask(|r| r.cpus = Some(17)),
            ServiceError::OutOfRange(_)
        ));
        let e = ask(|r| r.template = Some("nope".into()));
        assert!(matches!(e, ServiceError::UnknownTemplate(_)), "{e:?}");
        assert!(matches!(
            ask(|r| r.name = Some("Bad".into())),
            ServiceError::BadName(_)
        ));
        // Nothing was started or written.
        assert!(!cfg.state_dir.exists());
        assert!(svc.list(a).unwrap().is_empty());
    }

    #[test]
    fn a_template_outside_the_plan_is_unknown_template() {
        let e: ServiceError = SettingsError::TemplateNotInPlan("node".into()).into();
        assert!(matches!(&e, ServiceError::UnknownTemplate(_)));
        assert_eq!(e.to_string(), "template node is not in the plan");
    }

    #[test]
    fn an_unknown_name_and_another_accounts_name_are_not_found() {
        let (svc, cfg) = service("unknown");
        let a = &cfg.accounts[0];
        let req = RunRequest {
            script: "true".into(),
            ..Default::default()
        };
        assert_eq!(svc.run(a, "nope", req).unwrap_err(), not_found("nope"));
        assert_eq!(svc.show(a, "nope").unwrap_err(), not_found("nope"));
        assert_eq!(svc.delete(a, "nope").unwrap_err(), not_found("nope"));
        assert_eq!(svc.keep(a, "nope").unwrap_err(), not_found("nope"));
        assert_eq!(svc.fork(a, "nope", None).unwrap_err(), not_found("nope"));
        assert_eq!(not_found("nope").to_string(), "no sandbox nope");
    }

    #[test]
    fn library_errors_map_to_their_kinds() {
        let map = |e| from_library(e, "x");
        assert_eq!(map(LibError::NoSuchSandbox), not_found("x"));
        assert!(matches!(
            map(LibError::SandboxEnded("exit 0".into())),
            ServiceError::NotFound(_)
        ));
        assert!(matches!(
            map(LibError::Busy("a command is running".into())),
            ServiceError::Busy(_)
        ));
        assert!(matches!(
            map(LibError::LimitReached(Limit::RunningPerSandbox)),
            ServiceError::Busy(_)
        ));
        for quota in [Limit::SandboxesPerOwner, Limit::SavedPerOwner] {
            assert!(matches!(
                map(LibError::LimitReached(quota)),
                ServiceError::Quota(_)
            ));
        }
        for full in [Limit::Sandboxes, Limit::MapCount] {
            assert!(matches!(
                map(LibError::LimitReached(full)),
                ServiceError::ServerFull(_)
            ));
        }
        assert!(matches!(
            map(LibError::InvalidName("A".into())),
            ServiceError::BadName(_)
        ));
        let file = map(LibError::FileError("cat: can't open 'f'".into()));
        assert_eq!(file, ServiceError::File("cat: can't open 'f'".into()));
        assert!(matches!(map(LibError::FileTooLarge), ServiceError::File(_)));
        // The rest is internal, and its text, which can name host paths, is not shown.
        let e = map(LibError::RestoreFailed("/Users/x/saves/v1 is gone".into()));
        assert!(matches!(&e, ServiceError::Internal(t) if t.contains("/Users/x")));
        assert_eq!(e.to_string(), "internal error");
        assert!(matches!(
            map(LibError::Other("y".into())),
            ServiceError::Internal(_)
        ));
    }

    #[test]
    fn a_bad_env_name_is_refused_before_the_lookup() {
        let (svc, cfg) = service("env");
        let req = RunRequest {
            script: "true".into(),
            env: vec![("1A".into(), "v".into())],
            ..Default::default()
        };
        let e = svc.run(&cfg.accounts[0], "nope", req).unwrap_err();
        assert!(
            matches!(&e, ServiceError::BadName(t) if t.contains("1A")),
            "{e:?}"
        );
        assert!(is_shell_name("_a1") && !is_shell_name("a-b") && !is_shell_name(""));
    }

    #[test]
    fn expiry_is_the_idle_time_after_the_last_use_within_the_age() {
        let (svc, cfg) = service("expiry");
        let plan = cfg.plan_of(&cfg.accounts[0]).unwrap();
        let t0 = SystemTime::UNIX_EPOCH + Duration::from_secs(1_000_000);
        let mut entry = Entry {
            account: "test-a".into(),
            name: "x".into(),
            profile: ProfileKey {
                template: "minimal".into(),
                cpus: 2,
                memory_mib: 512,
                disk_mib: 1024,
                kernel_set: "q".into(),
                cpu_engine: crate::profiles::CpuEngine::Default,
            },
            kept: false,
            created_at: t0,
            last_used: t0,
            idle: Duration::from_secs(1800),
        };
        let v = svc.view(entry.clone(), StateView::Running, plan);
        assert_eq!(v.expires_at, Some(t0 + Duration::from_secs(1800)));
        assert_eq!(v.idle_minutes, 30);
        // Used late in its life: the age (86400 s) comes first.
        entry.last_used = t0 + Duration::from_secs(86_000);
        let v = svc.view(entry.clone(), StateView::Running, plan);
        assert_eq!(v.expires_at, Some(t0 + Duration::from_secs(86_400)));
        entry.kept = true;
        assert_eq!(svc.view(entry, StateView::Running, plan).expires_at, None);
    }

    #[test]
    fn a_long_blocked_host_is_cut() {
        assert_eq!(cut("example.com".into()), "example.com");
        assert_eq!(cut("a".repeat(300)).len(), 253);
        let wide = "é".repeat(200);
        assert!(cut(wide).len() <= 253);
    }
}
