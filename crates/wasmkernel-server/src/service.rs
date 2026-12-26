// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The sandbox operations the HTTP API calls, each by the caller's (account, environment) and a
//! name. The registry maps a name to its profile, and the owner of the caller's owner key in that
//! profile runs the sandbox. Caps count the whole account. Calls block.

use std::collections::{HashMap, HashSet};
use std::fmt;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex, MutexGuard};
use std::time::{Duration, Instant, SystemTime};

use wasmkernel_sandbox::{
    Cmd, Error as LibError, Exit, Info, Limit, Limits, Opened, Owner, Sandbox, State, StateView,
    Who,
};

use crate::archive::{self, ARCHIVE_TAR_LIMIT, ArchiveError};
use crate::caller::{self, Caller, check_id};
use crate::clock::Clock;
use crate::config::{Plan, ServerConfig};
use crate::egress::Refusals;
use crate::guest_http::{self, Bounded, GuestHttpError, HTTP_BODY_CAP, HttpAnswer, HttpCall};
use crate::hosts::{HostLists, Updated};
use crate::idempotency::Store;
use crate::names;
use crate::profiles::{ProfileKey, Profiles, Using};
use crate::registry::{Entry, InUse, LOCAL_HOST, Registry, Reservation};
use crate::settings::{self, Requested, SettingsError};
use crate::usage::{Event, Recorder};

/// The library's cap on a file and on stdin (its default, which the profiles keep).
pub const MAX_FILE_BYTES: usize = 16 << 20;
/// A blocked host longer than a DNS name is cut to this.
const MAX_HOST_LEN: usize = 253;
/// Generated names tried before a create gives up.
const NAME_TRIES: usize = 8;
/// How long a call that restored a sandbox being deleted waits for that delete to end.
const DELETE_WAIT: Duration = Duration::from_secs(5);
/// The library's file of a saved state: `<name>` and this, beside its data disk.
const SNAPSHOT_SUFFIX: &str = ".kwsnap.zst";

/// Why an operation failed. Every text but `Internal`'s is for the agent and names no host path.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ServiceError {
    OverCap(SettingsError),
    OutOfRange(SettingsError),
    /// An unknown template, or one outside the plan.
    UnknownTemplate(SettingsError),
    BadName(String),
    /// Also for another account's or another environment's sandbox.
    NotFound(String),
    NameTaken(String),
    Busy(String),
    Quota(String),
    ServerFull(String),
    /// The guest could not read or write a file: its own message.
    File(String),
    /// An `http` call's port has no listener in the guest.
    NothingListens(String),
    /// An `http` call's deadline came before the program's answer.
    TimedOut(String),
    /// The program's answer is not HTTP the service reads, or a pulled tar is not a tar.
    BadResponse(String),
    /// An archive past a cap: its text names the cap.
    OverLimit(String),
    /// A pushed archive the service refuses.
    BadArchive(String),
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
            | Self::File(t)
            | Self::NothingListens(t)
            | Self::TimedOut(t)
            | Self::BadResponse(t)
            | Self::OverLimit(t)
            | Self::BadArchive(t) => f.write_str(t),
            Self::Internal(_) => f.write_str("internal error"),
        }
    }
}

impl std::error::Error for ServiceError {}

impl From<ArchiveError> for ServiceError {
    fn from(e: ArchiveError) -> ServiceError {
        match e {
            ArchiveError::OverEntries | ArchiveError::OverBytes => {
                ServiceError::OverLimit(e.to_string())
            }
            _ => ServiceError::BadArchive(e.to_string()),
        }
    }
}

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

/// What the account's sandboxes take now, in all its environments.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct Usage {
    /// Its live sandboxes: each temporary one, and each kept one whose machine runs.
    pub live: u32,
    pub kept: u32,
    /// The kept sandboxes' saved files on the host.
    pub kept_bytes: u64,
    /// What the live sandboxes take.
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
    hosts: HostLists,
    registry: Registry,
    profiles: Profiles,
    usage: Recorder,
    idempotency: Arc<Store>,
    /// Creates, forks and keeps past their cap checks whose entries do not show them yet.
    admitted: Mutex<Vec<Admitted>>,
    next_admitted: AtomicU64,
    /// Kept bytes by (owner key, name), good while the snapshot file stays the same.
    sizes: Mutex<HashMap<(String, String), Size>>,
}

/// A new sandbox (`key`) or a new kept one (`keep`) that the caps count before its entry does.
struct Admitted {
    id: u64,
    account: String,
    key: Option<ProfileKey>,
    keep: bool,
}

/// An admitted call's place in the caps, until it drops.
struct Admission<'a> {
    svc: &'a Service,
    id: u64,
}

impl Drop for Admission<'_> {
    fn drop(&mut self) {
        lock(&self.svc.admitted).retain(|a| a.id != self.id);
    }
}

/// The kept bytes of a saved state, measured when its snapshot file had `stamp`.
struct Size {
    snapshot: PathBuf,
    stamp: (u64, SystemTime),
    bytes: u64,
}

/// A sandbox an operation found: its entry, the entry's id and a handle on the sandbox, with
/// holds for the call: no expiry takes the entry, and `close_idle` leaves its profile open.
struct Found<'a> {
    id: u64,
    entry: Entry,
    sandbox: Sandbox,
    _use: InUse<'a>,
    _profile: Using,
}

/// An owner in an open profile and what its `list` shows.
type Listed = Option<(Owner, Vec<Info>)>;

fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(|e| e.into_inner())
}

impl Service {
    /// Loads `<state_dir>/registry.json` as it is. One `Refusals` serves every profile.
    pub fn new(cfg: impl Into<Arc<ServerConfig>>, clock: Arc<dyn Clock>) -> Service {
        let cfg = cfg.into();
        let refusals = Refusals::new();
        let hosts = HostLists::load(&cfg.state_dir);
        let registry =
            Registry::load_with_clock(cfg.state_dir.join("registry.json"), clock.clone());
        let profiles = Profiles::new(cfg.clone(), refusals.clone(), hosts.clone(), clock.clone());
        let usage = Recorder::new(&cfg.state_dir);
        let idempotency = Store::new(&cfg.state_dir);
        Service {
            cfg,
            clock,
            refusals,
            hosts,
            registry,
            profiles,
            usage,
            idempotency,
            admitted: Mutex::new(Vec::new()),
            next_admitted: AtomicU64::new(0),
            sizes: Mutex::new(HashMap::new()),
        }
    }

    /// The service of a new process. No machine outlives its process: every live disk goes,
    /// and every temporary sandbox with its files. Kept ones stay; each opens on its next call,
    /// from the kernel set its entry names.
    pub fn start(cfg: impl Into<Arc<ServerConfig>>, clock: Arc<dyn Clock>) -> Service {
        let cfg = cfg.into();
        clear_live_disks(&cfg.state_dir);
        let svc = Service::new(cfg, clock);
        for (id, entry) in svc.registry.ready() {
            if !entry.kept {
                if let Err(e) =
                    svc.remove(&entry.account, &entry.environment, &entry.name, Some(id))
                {
                    eprintln!(
                        "wasmkernel-server: warning: the temporary sandbox {} of account {} \
                         environment {} was not removed at start: {e:?}",
                        entry.name, entry.account, entry.environment
                    );
                }
            } else if !svc.cfg.kernel_sets.contains_key(&entry.profile.kernel_set) {
                eprintln!(
                    "wasmkernel-server: warning: the kept sandbox {} of account {} environment {} \
                     needs kernel set {}, which the config does not have",
                    entry.name, entry.account, entry.environment, entry.profile.kernel_set
                );
            }
        }
        svc
    }

    /// Saves every kept sandbox whose machine runs, then shuts every profile down; later calls
    /// answer `ServerFull`. For the end of the process, once no request is left.
    pub fn shutdown(&self) {
        let entries = self.entries();
        for (at, owner) in self.running_kept(&entries) {
            let entry = &entries[at];
            if let Err(e) = owner.named(&entry.name).save() {
                eprintln!(
                    "wasmkernel-server: warning: the kept sandbox {} of account {} environment {} \
                     was not saved at shutdown: {e}",
                    entry.name, entry.account, entry.environment
                );
            }
        }
        self.profiles.shutdown();
    }

    /// The config the service runs on.
    pub fn config(&self) -> &Arc<ServerConfig> {
        &self.cfg
    }

    /// The profiles the sandboxes run in.
    pub fn profiles(&self) -> &Profiles {
        &self.profiles
    }

    /// Each environment's stored hosts and network, which the egress policy reads.
    pub fn hosts(&self) -> &HostLists {
        &self.hosts
    }

    /// The answers kept per `Idempotency-Key`, which the HTTP API's gate uses.
    pub fn idempotency(&self) -> &Arc<Store> {
        &self.idempotency
    }

    /// Stores the caller's hosts and network for its environment, as its plan allows; the gate
    /// calls it for every call, so the egress follows each environment's latest token. A deleted
    /// environment's late tokens store none while it is closed.
    pub fn update_hosts(&self, caller: &Caller) -> Result<Updated, ServiceError> {
        let plan = self.plan(caller)?;
        let closed = || self.registry.closed(&caller.account, &caller.environment);
        if closed() {
            return Ok(Updated::default());
        }
        let updated = self.hosts.update(caller, plan);
        // A delete that began meanwhile may have forgotten the list before this write.
        if updated.changed && closed() {
            self.hosts.forget(&caller.owner_key());
        }
        Ok(updated)
    }

    /// An archive command's time limit: the plan's longest.
    fn archive_limit(&self, caller: &Caller) -> Result<Duration, ServiceError> {
        let plan = self.plan(caller)?;
        let ms = plan.max_time_limit_secs.saturating_mul(1000);
        Ok(settings::time_limit(Some(ms), plan)?)
    }

    fn plan(&self, caller: &Caller) -> Result<&Plan, ServiceError> {
        self.cfg.plans.get(&caller.plan).ok_or_else(|| {
            ServiceError::Internal(format!(
                "account {} has the plan {}, which the config does not have",
                caller.account, caller.plan
            ))
        })
    }

    /// A new sandbox with the granted settings; the name asked for, else a generated one. Only a
    /// fresh start is a new sandbox: a leftover saved state of the name is registered as kept,
    /// never deleted, and the create answers `NameTaken`.
    pub fn create(&self, caller: &Caller, req: Requested) -> Result<SandboxView, ServiceError> {
        let plan = self.plan(caller)?;
        let granted = settings::grant(&req, plan, &self.cfg.templates)?;
        let key = ProfileKey::new(&granted, &self.cfg.kernel_set);
        let mut reservation = self.reserve(caller, req.name.as_deref())?;
        let name = reservation.name().to_string();
        let _admission = self.admit(caller, plan, Some(&key), granted.keep)?;
        let others = match granted.keep {
            true => self.kept_bytes_of(&caller.account, None)?,
            false => 0,
        };
        if others > plan.max_kept_bytes {
            return Err(over_kept_bytes(others, plan));
        }
        let owner_key = caller.owner_key();
        let started = self.holding(&key, &owner_key, &name, |owner| start_fresh(owner, &name));
        // Taken after the start: a base build is no idle time.
        let now = self.clock.now();
        let (started, _profile) = started?;
        let mut entry = Entry {
            account: caller.account.clone(),
            environment: caller.environment.clone(),
            host: LOCAL_HOST.to_string(),
            plan: caller.plan.clone(),
            name: name.clone(),
            profile: key.clone(),
            kept: granted.keep,
            created_at: now,
            last_used: now,
            idle: granted.idle,
        };
        let sandbox = match started {
            Started::Fresh(sandbox) => sandbox,
            Started::Leftover => {
                entry.kept = true;
                reservation.commit(entry)?;
                eprintln!(
                    "wasmkernel-server: warning: account {} environment {} had a saved sandbox \
                     {name} with no registry entry; it is registered as kept",
                    caller.account, caller.environment
                );
                return Err(ServiceError::NameTaken(format!(
                    "a kept sandbox named {name} already exists"
                )));
            }
        };
        let mut kept_bytes = None;
        if granted.keep {
            if let Err(e) = sandbox.save() {
                self.discard(&key, &owner_key, &name);
                return Err(from_library(e, &name));
            }
            let bytes = match self.kept_bytes(&entry) {
                Ok(bytes) => bytes,
                Err(e) => {
                    self.discard(&key, &owner_key, &name);
                    return Err(e);
                }
            };
            if others + bytes > plan.max_kept_bytes {
                self.discard(&key, &owner_key, &name);
                return Err(keeping_over(&name, others + bytes, plan));
            }
            kept_bytes = Some(bytes);
        }
        self.commit(&mut reservation, &entry)?;
        self.record(Event::Create, &entry, None, None);
        if kept_bytes.is_some() {
            self.record(Event::Keep, &entry, None, kept_bytes);
        }
        Ok(self.view(entry, StateView::Running))
    }

    /// Runs one command to its end or its time limit.
    pub fn run(
        &self,
        caller: &Caller,
        name: &str,
        req: RunRequest,
    ) -> Result<RunResult, ServiceError> {
        let limit = settings::time_limit(req.timeout, self.plan(caller)?)?;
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
        let found = self.find(caller, name)?;
        // Wall time, as the policy stamps each refusal.
        let mark = SystemTime::now();
        let started = Instant::now();
        let out = found.sandbox.run(cmd, Limits::time(limit));
        let duration = started.elapsed();
        // No second try when the machine ended: the command may have run.
        let out = out.map_err(|e| self.failed(&found, e))?;
        self.used(&found);
        self.record(Event::Run, &found.entry, Some(duration), None);
        let blocked = self
            .refusals
            .since(&caller.owner_key(), name, mark)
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
        caller: &Caller,
        name: &str,
        path: &str,
        bytes: Vec<u8>,
    ) -> Result<u64, ServiceError> {
        let (found, done) =
            self.on_sandbox(caller, name, |sb| sb.write_file(path, &bytes, Who::Root))?;
        done.map_err(|e| self.failed(&found, e))?;
        self.used(&found);
        Ok(bytes.len() as u64)
    }

    /// Reads `path` as root.
    pub fn read_file(
        &self,
        caller: &Caller,
        name: &str,
        path: &str,
    ) -> Result<Vec<u8>, ServiceError> {
        let (found, done) = self.on_sandbox(caller, name, |sb| sb.read_file(path, Who::Root))?;
        let bytes = done.map_err(|e| self.failed(&found, e))?;
        self.used(&found);
        Ok(bytes)
    }

    /// Unpacks `tar` at `path` (relative: from `user`'s home), as `user` or, with `as_root`, as
    /// root: the regular files and their bytes. The archive is checked and rewritten first
    /// (`archive::normalize`), so a bad one writes nothing; the unpack runs under the plan's
    /// longest time limit.
    pub fn put_archive(
        &self,
        caller: &Caller,
        name: &str,
        path: &str,
        tar: Vec<u8>,
        as_root: bool,
    ) -> Result<(u32, u64), ServiceError> {
        let target = archive::guest_path(path).map_err(ServiceError::BadName)?;
        let limit = self.archive_limit(caller)?;
        let normalized = archive::normalize(&tar)?;
        // Gone before the parts are written: at most two whole copies at once.
        drop(tar);
        let found = self.find(caller, name)?;
        let unpacked = archive::unpack(&found.sandbox, &normalized.tar, &target, as_root, limit);
        let out = unpacked.map_err(|e| self.failed(&found, e))?;
        self.used(&found);
        match out.exit {
            Exit::Status(0) => Ok((normalized.files, normalized.bytes)),
            Exit::TimedOut => Err(ServiceError::TimedOut(format!(
                "unpacking the archive at {path} in sandbox {name} took over the plan's {} s",
                limit.as_secs()
            ))),
            exit => Err(ServiceError::File(archive::failure(&out.stderr, exit))),
        }
    }

    /// A tar of `path` (relative: from `user`'s home), read as root: a folder's contents, or one
    /// file; and its count of entries. The guest's tar is untrusted: it is counted, and read no
    /// further than `ARCHIVE_TAR_LIMIT`.
    pub fn get_archive(
        &self,
        caller: &Caller,
        name: &str,
        path: &str,
    ) -> Result<(Vec<u8>, u32), ServiceError> {
        let target = archive::guest_path(path).map_err(ServiceError::BadName)?;
        let limit = self.archive_limit(caller)?;
        let found = self.find(caller, name)?;
        let packed = archive::pack(&found.sandbox, &target, limit);
        let packed = packed.map_err(|e| self.failed(&found, e))?;
        self.used(&found);
        if packed.over {
            return Err(ServiceError::OverLimit(format!(
                "the archive of {path} has over {ARCHIVE_TAR_LIMIT} bytes of tar, the cap"
            )));
        }
        match packed.exit {
            Exit::Status(0) => {}
            Exit::Status(archive::MISSING) => {
                return Err(ServiceError::NotFound(format!(
                    "no file or folder {path} in sandbox {name}"
                )));
            }
            Exit::TimedOut => {
                return Err(ServiceError::TimedOut(format!(
                    "packing {path} in sandbox {name} took over the plan's {} s",
                    limit.as_secs()
                )));
            }
            exit => return Err(ServiceError::File(archive::failure(&packed.stderr, exit))),
        }
        let bad = |why: String| {
            ServiceError::BadResponse(format!("sandbox {name} gave a bad tar of {path}: {why}"))
        };
        if let Some(why) = packed.broke {
            return Err(bad(why));
        }
        let contents = archive::contents(&packed.tar).map_err(|e| match e {
            ArchiveError::OverEntries | ArchiveError::OverBytes => e.into(),
            e => bad(e.to_string()),
        })?;
        Ok((packed.tar, contents.entries))
    }

    /// One HTTP exchange with the program on `call.port` in the sandbox, over a stream into the
    /// guest (no host port is opened). `call.timeout` bounds the connect and the exchange
    /// together. Each call is a use of the sandbox.
    pub fn http(
        &self,
        caller: &Caller,
        name: &str,
        call: HttpCall,
    ) -> Result<HttpAnswer, ServiceError> {
        let asked = u64::try_from(call.timeout.as_millis()).unwrap_or(u64::MAX);
        settings::time_limit(Some(asked), self.plan(caller)?)?;
        if call.port == 0 {
            let max = u64::from(u16::MAX);
            let (setting, asked, min) = ("port", 0, 1);
            return Err(SettingsError::OutOfRange {
                setting,
                asked,
                min,
                max,
            }
            .into());
        }
        guest_http::check(&call).map_err(ServiceError::BadName)?;
        let (port, deadline) = (call.port, Instant::now() + call.timeout);
        let (found, connected) = self.on_sandbox(caller, name, |sb| {
            match deadline.checked_duration_since(Instant::now()) {
                Some(left) if !left.is_zero() => sb.connect(port, left),
                _ => Err(LibError::ConnectTimedOut(port, call.timeout)),
            }
        })?;
        let mut stream = match connected {
            Ok(stream) => stream,
            Err(LibError::ConnectRefused(_)) => {
                self.used(&found);
                return Err(ServiceError::NothingListens(format!(
                    "nothing listens on port {port} in sandbox {name}"
                )));
            }
            Err(LibError::ConnectTimedOut(_, after)) => {
                self.used(&found);
                return Err(ServiceError::TimedOut(format!(
                    "connecting to port {port} in sandbox {name} timed out after {} ms",
                    after.as_millis()
                )));
            }
            Err(e) => return Err(self.failed(&found, e)),
        };
        let bounded = &mut Bounded::new(&mut stream, deadline);
        let answer = guest_http::exchange(bounded, &call, deadline, HTTP_BODY_CAP);
        // Closed before the call returns, so a later keep or fork never saves it open.
        drop(stream);
        self.used(&found);
        answer.map_err(|e| match e {
            GuestHttpError::BadCall(why) => ServiceError::BadName(why),
            GuestHttpError::TimedOut => ServiceError::TimedOut(format!(
                "the program on port {port} in sandbox {name} did not answer within {} ms",
                call.timeout.as_millis()
            )),
            GuestHttpError::BadResponse(why) => ServiceError::BadResponse(format!(
                "bad answer from the program on port {port} in sandbox {name}: {why}"
            )),
        })
    }

    /// A new temporary sandbox in the same profile, branched from `name` now.
    pub fn fork(
        &self,
        caller: &Caller,
        name: &str,
        new_name: Option<String>,
    ) -> Result<SandboxView, ServiceError> {
        if let Some(n) = &new_name {
            names::check(n)?;
        }
        let plan = self.plan(caller)?;
        let (_, parent) = self
            .registry
            .get(&caller.account, &caller.environment, name)
            .ok_or_else(|| not_found(name))?;
        let mut reservation = self.reserve(caller, new_name.as_deref())?;
        let child = reservation.name().to_string();
        let _admission = self.admit(caller, plan, Some(&parent.profile), false)?;
        let (found, forked) = self.on_sandbox(caller, name, |sb| sb.fork(&child))?;
        if let Err(e) = forked {
            // The library refuses a child name that is open or has a saved state with `Busy`
            // naming the child; that is a taken name, not a busy parent.
            return Err(match e {
                LibError::Busy(why)
                    if why == format!("{child} is open")
                        || why == format!("{child} has a saved state") =>
                {
                    ServiceError::NameTaken(format!("a sandbox named {child} already exists"))
                }
                e => self.failed(&found, e),
            });
        }
        self.used(&found);
        let now = self.clock.now();
        // The child is made where its parent runs, in the parent's environment.
        let entry = Entry {
            account: caller.account.clone(),
            environment: caller.environment.clone(),
            host: found.entry.host.clone(),
            plan: caller.plan.clone(),
            name: child,
            profile: found.entry.profile.clone(),
            kept: false,
            created_at: now,
            last_used: now,
            idle: found.entry.idle,
        };
        self.commit(&mut reservation, &entry)?;
        self.record(Event::Create, &entry, None, None);
        Ok(self.view(entry, StateView::Running))
    }

    /// Saves the sandbox and marks it kept; the bytes its saved state takes on the host. Over
    /// the plan's count or bytes of kept sandboxes, `Quota` with the numbers: a temporary one
    /// stays temporary. Keeping a kept sandbox again is a checkpoint, refused only while the
    /// account is over its bytes. A kept size that cannot be measured is an error, never 0.
    pub fn keep(&self, caller: &Caller, name: &str) -> Result<u64, ServiceError> {
        let plan = self.plan(caller)?;
        let (_, entry) = self
            .registry
            .get(&caller.account, &caller.environment, name)
            .ok_or_else(|| not_found(name))?;
        let _admission = match entry.kept {
            true => None,
            false => Some(self.admit(caller, plan, None, true)?),
        };
        let others = self.kept_bytes_of(&caller.account, Some((&caller.environment, name)))?;
        let own = if entry.kept {
            self.kept_bytes(&entry)?
        } else {
            0
        };
        if others + own > plan.max_kept_bytes {
            return Err(over_kept_bytes(others + own, plan));
        }
        let (found, saved) = self.on_sandbox(caller, name, |sb| sb.save())?;
        saved.map_err(|e| self.failed(&found, e))?;
        self.used(&found);
        let bytes = self.kept_bytes(&found.entry)?;
        if !found.entry.kept && others + bytes > plan.max_kept_bytes {
            // Its save goes with it when it ends.
            return Err(keeping_over(name, others + bytes, plan));
        }
        self.registry
            .set_kept(&caller.account, &caller.environment, name, found.id, true)?;
        self.record(Event::Keep, &found.entry, None, Some(bytes));
        Ok(bytes)
    }

    /// Ends the sandbox, kept or not: its machine, its saved state and its entry.
    pub fn delete(&self, caller: &Caller, name: &str) -> Result<(), ServiceError> {
        self.remove(&caller.account, &caller.environment, name, None)?
            .then_some(())
            .ok_or_else(|| not_found(name))
    }

    /// Deletes every sandbox of the environment, kept ones too, as `delete` does, then its hosts
    /// and idempotency answers; how many went. A create or fork in it is `Busy` meanwhile and for
    /// `CLOSED_FOR` after. A sandbox left at the end is named in a `Busy`, and the environment
    /// stays closed until a later call deletes the rest.
    pub fn delete_environment(
        &self,
        account: &str,
        environment: &str,
    ) -> Result<u32, ServiceError> {
        // A key-mode account keeps the id 0.1.x took; the config refuses a `:` in it.
        if !self.cfg.accounts.iter().any(|a| a.id == account) {
            check_id("account", account)?;
        }
        check_id("environment", environment)?;
        let mark = self.registry.mark_environment(account, environment)?;
        let (mut deleted, mut failed) = (0, Vec::new());
        for entry in self.registry.of_environment(account, environment) {
            match self.remove(account, environment, &entry.name, None) {
                Ok(true) => deleted += 1,
                // Another delete has it: `left_in` waits for its end.
                Ok(false) => {}
                Err(e) => {
                    eprintln!(
                        "wasmkernel-server: warning: the sandbox {} of account {account} \
                         environment {environment} was not deleted: {e:?}",
                        entry.name
                    );
                    failed.push(entry.name);
                }
            }
        }
        let mut left = self.registry.left_in(account, environment, DELETE_WAIT);
        for name in failed {
            if !left.contains(&name) {
                left.push(name);
            }
        }
        if !left.is_empty() {
            return Err(ServiceError::Busy(format!(
                "the environment's sandboxes {} were not deleted ({deleted} were); call again",
                left.join(", ")
            )));
        }
        let owner_key = caller::owner_key(account, environment);
        self.hosts.forget(&owner_key);
        self.idempotency.forget_scope(&owner_key);
        mark.finish();
        Ok(deleted)
    }

    /// The sandboxes of the caller's environment by name.
    pub fn list(&self, caller: &Caller) -> Result<Vec<SandboxView>, ServiceError> {
        let entries = self
            .registry
            .of_environment(&caller.account, &caller.environment);
        let states = self.states(&entries);
        Ok(entries
            .into_iter()
            .zip(states)
            .map(|(entry, state)| self.view(entry, state))
            .collect())
    }

    pub fn show(&self, caller: &Caller, name: &str) -> Result<SandboxView, ServiceError> {
        let (_, entry) = self
            .registry
            .get(&caller.account, &caller.environment, name)
            .ok_or_else(|| not_found(name))?;
        let state = self.states(std::slice::from_ref(&entry))[0];
        Ok(self.view(entry, state))
    }

    /// The account's plan and what its sandboxes in all its environments take, from the
    /// registry and the saved files: it opens no profile. A kept size that cannot be measured
    /// is an error.
    pub fn account_view(&self, caller: &Caller) -> Result<AccountView, ServiceError> {
        let plan = self.plan(caller)?.clone();
        let entries = self.registry.of(&caller.account);
        let mut usage = Usage::default();
        for entry in entries.iter().filter(|e| e.kept) {
            usage.kept += 1;
            usage.kept_bytes += self.kept_bytes(entry)?;
        }
        for entry in self.live(entries) {
            usage.live += 1;
            usage.cpus += entry.profile.cpus;
            usage.memory_mib += entry.profile.memory_mib;
            usage.disk_mib += u64::from(entry.profile.disk_mib);
        }
        Ok(AccountView {
            id: caller.account.clone(),
            plan,
            usage,
        })
    }

    /// Deletes each temporary sandbox past its idle time or its plan's age that no call holds.
    pub(crate) fn expire(&self) {
        let now = self.clock.now();
        for (id, entry) in self.registry.ready() {
            if entry.kept {
                continue;
            }
            let max_age = self.max_age(&entry);
            let expired = |e: &Entry| expires_at(e, max_age).is_some_and(|at| at <= now);
            if let Some(entry) = self.registry.begin_expire(
                &entry.account,
                &entry.environment,
                &entry.name,
                id,
                expired,
            ) && let Err(e) = self.end(id, &entry)
            {
                eprintln!(
                    "wasmkernel-server: warning: the expired sandbox {} of account {} environment \
                     {} was not removed: {e:?}",
                    entry.name, entry.account, entry.environment
                );
            }
        }
    }

    /// A `sample` usage line for each live sandbox, with the kept bytes of a kept one. A size
    /// that cannot be measured is logged and left out; it is not stored, so a keep measures again.
    pub(crate) fn sample_usage(&self) {
        for entry in self.live(self.entries()) {
            let mut kept_bytes = None;
            if entry.kept {
                match self.kept_bytes(&entry) {
                    Ok(bytes) => kept_bytes = Some(bytes),
                    Err(e) => eprintln!("wasmkernel-server: warning: {e:?}; the sample has none"),
                }
            }
            self.record(Event::Sample, &entry, None, kept_bytes);
        }
    }

    fn record(&self, event: Event, entry: &Entry, took: Option<Duration>, kept: Option<u64>) {
        self.usage
            .record(self.clock.now(), event, entry, took, kept);
    }

    /// The age limit of the entry's plan; none for a plan, or an older entry's account, no
    /// longer in the config.
    fn max_age(&self, entry: &Entry) -> Option<Duration> {
        let plan = match entry.plan.as_str() {
            "" => {
                let account = self.cfg.accounts.iter().find(|a| a.id == entry.account)?;
                self.cfg.plan_of(account)?
            }
            id => self.cfg.plans.get(id)?,
        };
        Some(Duration::from_secs(plan.max_age_secs))
    }

    /// Holds the name asked for (checked), or a generated one, in the caller's environment.
    fn reserve(
        &self,
        caller: &Caller,
        asked: Option<&str>,
    ) -> Result<Reservation<'_>, ServiceError> {
        let (account, environment) = (&caller.account, &caller.environment);
        if let Some(name) = asked {
            names::check(name)?;
            return self.registry.reserve(account, environment, name);
        }
        for _ in 0..NAME_TRIES {
            match self
                .registry
                .reserve(account, environment, &names::generate())
            {
                Err(ServiceError::NameTaken(_)) => continue,
                other => return other,
            }
        }
        Err(ServiceError::Internal(format!(
            "{NAME_TRIES} generated names were all taken"
        )))
    }

    /// Checks the caps for a new sandbox in the profile `key` and for one more kept sandbox
    /// (`keep`), and holds its place in them until the returned value drops. The plan's caps
    /// count the account's sandboxes in all its environments and answer `Quota`; the server's
    /// answer `ServerFull`.
    fn admit(
        &self,
        caller: &Caller,
        plan: &Plan,
        key: Option<&ProfileKey>,
        keep: bool,
    ) -> Result<Admission<'_>, ServiceError> {
        let account = &caller.account;
        let mut admitted = lock(&self.admitted);
        let entries = self.entries();
        let theirs = |a: &&Admitted| &a.account == account;
        if keep {
            let kept = entries
                .iter()
                .filter(|e| &e.account == account && e.kept)
                .count()
                + admitted.iter().filter(theirs).filter(|a| a.keep).count()
                + 1;
            if kept > plan.max_kept as usize {
                return Err(ServiceError::Quota(format!(
                    "the account would have {kept} kept sandboxes, over the plan's cap of {}",
                    plan.max_kept
                )));
            }
        }
        if let Some(key) = key {
            let live = self.live(entries);
            let mine = live.iter().filter(|e| &e.account == account).count()
                + admitted
                    .iter()
                    .filter(theirs)
                    .filter(|a| a.key.is_some())
                    .count()
                + 1;
            if mine > plan.max_live as usize {
                return Err(ServiceError::Quota(format!(
                    "the account would have {mine} live sandboxes, over the plan's cap of {}",
                    plan.max_live
                )));
            }
            let keys = live
                .iter()
                .map(|e| &e.profile)
                .chain(admitted.iter().filter_map(|a| a.key.as_ref()))
                .chain([key]);
            let (mut cpus, mut memory, mut disk) = (0u64, 0u64, 0u64);
            for k in keys {
                cpus += u64::from(k.cpus);
                memory += k.memory_mib;
                disk += u64::from(k.disk_mib);
            }
            let server = &self.cfg.server;
            let full = if cpus > u64::from(server.max_cpus) {
                Some(format!("{cpus} cpus, over its cap of {}", server.max_cpus))
            } else if memory > server.max_memory_mib {
                let cap = server.max_memory_mib;
                Some(format!("{memory} MiB of memory, over its cap of {cap} MiB"))
            } else if disk > server.max_disk_mib {
                let cap = server.max_disk_mib;
                Some(format!("{disk} MiB of disk, over its cap of {cap} MiB"))
            } else {
                None
            };
            if let Some(full) = full {
                return Err(ServiceError::ServerFull(format!(
                    "the server would promise {full}"
                )));
            }
        }
        let id = self.next_admitted.fetch_add(1, Ordering::Relaxed);
        admitted.push(Admitted {
            id,
            account: account.clone(),
            key: key.cloned(),
            keep,
        });
        Ok(Admission { svc: self, id })
    }

    /// Every entry but those reserved or being deleted.
    fn entries(&self) -> Vec<Entry> {
        self.registry.ready().into_iter().map(|(_, e)| e).collect()
    }

    /// The live ones of `entries`: each temporary one, and each kept one whose machine runs.
    fn live(&self, entries: Vec<Entry>) -> Vec<Entry> {
        let running: HashSet<usize> = self
            .running_kept(&entries)
            .into_iter()
            .map(|(at, _)| at)
            .collect();
        entries
            .into_iter()
            .enumerate()
            .filter(|(at, e)| !e.kept || running.contains(at))
            .map(|(_, e)| e)
            .collect()
    }

    /// The kept ones of `entries` whose machine runs, by index, each with its owner: one `list`
    /// per owner in an open profile; no profile is opened. An owner whose list fails has none
    /// (logged).
    fn running_kept(&self, entries: &[Entry]) -> Vec<(usize, Owner)> {
        let mut lists: HashMap<(&ProfileKey, String), Listed> = HashMap::new();
        let mut running = Vec::new();
        for (at, entry) in entries.iter().enumerate().filter(|(_, e)| e.kept) {
            let owner_key = entry.owner_key();
            let listed = lists
                .entry((&entry.profile, owner_key.clone()))
                .or_insert_with(|| {
                    let owner = self.profiles.peek(&entry.profile, &owner_key)?;
                    match owner.list() {
                        Ok(infos) => Some((owner, infos)),
                        Err(e) => {
                            eprintln!(
                                "wasmkernel-server: warning: the sandboxes of account {} \
                                 environment {} in profile {} were not listed: {e}",
                                entry.account,
                                entry.environment,
                                entry.profile.id()
                            );
                            None
                        }
                    }
                });
            if let Some((owner, infos)) = listed
                && infos
                    .iter()
                    .any(|i| i.name == entry.name && i.state == StateView::Running)
            {
                running.push((at, owner.clone()));
            }
        }
        running
    }

    /// Commits a started sandbox's entry; a failed commit discards the sandbox while its name is
    /// still held.
    fn commit(&self, reservation: &mut Reservation<'_>, entry: &Entry) -> Result<(), ServiceError> {
        if let Err(e) = reservation.commit(entry.clone()) {
            self.discard(&entry.profile, &entry.owner_key(), &entry.name);
            return Err(e);
        }
        Ok(())
    }

    /// Runs `f` with the owner of `owner_key` in profile `key`, the profile held open meanwhile;
    /// again with a new owner when the profile was shut down under the first.
    fn with_owner<T>(
        &self,
        key: &ProfileKey,
        owner_key: &str,
        name: &str,
        f: impl FnMut(&Owner) -> Result<T, LibError>,
    ) -> Result<T, ServiceError> {
        self.holding(key, owner_key, name, f).map(|(done, _)| done)
    }

    /// `with_owner`, the profile still held when it returns.
    fn holding<T>(
        &self,
        key: &ProfileKey,
        owner_key: &str,
        name: &str,
        mut f: impl FnMut(&Owner) -> Result<T, LibError>,
    ) -> Result<(T, Using), ServiceError> {
        let mut tries = 0;
        loop {
            let using = self.profiles.using(key, owner_key)?;
            match f(using.owner()) {
                Err(LibError::OwnerClosed) if tries < 2 => tries += 1,
                done => {
                    return done.map(|t| (t, using)).map_err(|e| from_library(e, name));
                }
            }
        }
    }

    /// The entry of `name` in the caller's environment, a handle on its sandbox and a hold on the
    /// entry. A live or suspended one is used as it is; one not live here (its profile was
    /// closed, or a kept one ended) is restored from its saved state. A temporary with nothing
    /// left of it goes: `NotFound`.
    fn find(&self, caller: &Caller, name: &str) -> Result<Found<'_>, ServiceError> {
        let (account, environment) = (&caller.account, &caller.environment);
        let (id, entry, hold) = self
            .registry
            .acquire(account, environment, name)
            .ok_or_else(|| not_found(name))?;
        let found = self.holding(&entry.profile, &caller.owner_key(), name, |owner| {
            let handle = owner.named(name);
            match handle.state() {
                Ok(State::Ended(_)) if !entry.kept => Ok(None),
                Ok(State::Ended(_)) | Err(LibError::NoSuchSandbox) => owner.open(name).map(Some),
                Ok(_) => Ok(Some(handle)),
                Err(e) => Err(e),
            }
        })?;
        let ended = || {
            let _ = self.remove(account, environment, name, Some(id));
            ServiceError::NotFound(format!("sandbox {name} has ended"))
        };
        let (Some(sandbox), profile) = found else {
            return Err(ended());
        };
        if !self.registry.current(account, environment, name, id) {
            // Deleted while this call restored it: what it started goes, under a hold on the
            // name, so no create of the name can take this machine meanwhile. A create that
            // holds the name already closes a machine it finds.
            if sandbox.opened().is_some()
                && let Some(_hold) =
                    self.registry
                        .reserve_after_delete(account, environment, name, DELETE_WAIT)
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
        Ok(Found {
            id,
            entry,
            sandbox,
            _use: hold,
            _profile: profile,
        })
    }

    /// `op` on the sandbox `name`. When the machine of a kept sandbox ended under it, the
    /// sandbox is found again, restored from its last save, and `op` runs once more. Not for a
    /// command, which must never run twice.
    fn on_sandbox<T>(
        &self,
        caller: &Caller,
        name: &str,
        mut op: impl FnMut(&Sandbox) -> Result<T, LibError>,
    ) -> Result<(Found<'_>, Result<T, LibError>), ServiceError> {
        let found = self.find(caller, name)?;
        let done = op(&found.sandbox);
        if !(found.entry.kept && matches!(done, Err(LibError::SandboxEnded(_)))) {
            return Ok((found, done));
        }
        drop(found);
        let found = self.find(caller, name)?;
        let done = op(&found.sandbox);
        Ok((found, done))
    }

    fn used(&self, found: &Found<'_>) {
        let now = self.clock.now();
        let e = &found.entry;
        self.registry
            .touch(&e.account, &e.environment, &e.name, found.id, now);
    }

    /// The error of a call on a found sandbox. A temporary one whose machine ended goes; a kept
    /// one starts again from its last save on its next call.
    fn failed(&self, found: &Found<'_>, e: LibError) -> ServiceError {
        let entry = &found.entry;
        let name = &entry.name;
        match e {
            LibError::SandboxEnded(_) if entry.kept => ServiceError::Busy(format!(
                "sandbox {name} ended; its next call starts it again from its last save"
            )),
            LibError::SandboxEnded(_) => {
                let _ = self.remove(&entry.account, &entry.environment, name, Some(found.id));
                ServiceError::NotFound(format!("sandbox {name} has ended"))
            }
            e => from_library(e, name),
        }
    }

    /// Deletes a sandbox; false when there was no entry (or another delete has it).
    fn remove(
        &self,
        account: &str,
        environment: &str,
        name: &str,
        id: Option<u64>,
    ) -> Result<bool, ServiceError> {
        let Some((id, entry)) = self.registry.begin_delete(account, environment, name, id) else {
            return Ok(false);
        };
        self.end(id, &entry)?;
        Ok(true)
    }

    /// The end of a sandbox being deleted: its machine, its saved state, its blocked-host log, a
    /// usage line, then its entry. A failure to end it gives the entry back.
    fn end(&self, id: u64, entry: &Entry) -> Result<(), ServiceError> {
        let (account, environment) = (entry.account.as_str(), entry.environment.as_str());
        let (owner_key, name) = (entry.owner_key(), entry.name.as_str());
        let ended = self.with_owner(&entry.profile, &owner_key, name, |owner| {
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
            self.registry.cancel_delete(account, environment, name, id);
            return Err(e);
        }
        self.refusals.forget(&owner_key, name);
        lock(&self.sizes).remove(&(owner_key, name.to_string()));
        self.record(Event::Delete, entry, None, None);
        self.registry.remove(account, environment, name, id)
    }

    /// Removes what a create or fork started before its entry was committed.
    fn discard(&self, key: &ProfileKey, owner_key: &str, name: &str) {
        let _ = self.with_owner(key, owner_key, name, |owner| {
            let _ = owner.named(name).close();
            match owner.delete_saved(name) {
                Ok(()) | Err(LibError::NoSavedState) => Ok(()),
                Err(e) => Err(e),
            }
        });
        self.refusals.forget(owner_key, name);
        lock(&self.sizes).remove(&(owner_key.to_string(), name.to_string()));
    }

    /// The state of each entry as the library has it, without opening a profile: one that is
    /// not open rests on disk.
    fn states(&self, entries: &[Entry]) -> Vec<StateView> {
        let mut lists: Vec<(&ProfileKey, String, Option<Vec<Info>>)> = Vec::new();
        entries
            .iter()
            .map(|entry| {
                let owner_key = entry.owner_key();
                let at = lists
                    .iter()
                    .position(|(k, o, _)| **k == entry.profile && *o == owner_key);
                let at = match at {
                    Some(at) => at,
                    None => {
                        let infos = self
                            .profiles
                            .peek(&entry.profile, &owner_key)
                            .and_then(|owner| owner.list().ok());
                        lists.push((&entry.profile, owner_key, infos));
                        lists.len() - 1
                    }
                };
                match &lists[at].2 {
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

    /// The expiry shown is the one `expire` keeps: by the entry's plan.
    fn view(&self, entry: Entry, state: StateView) -> SandboxView {
        let expires_at = expires_at(&entry, self.max_age(&entry));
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

    /// The kept bytes of the account's kept sandboxes in all its environments but `except`
    /// (environment, name); an error when one that is still there cannot be measured.
    fn kept_bytes_of(
        &self,
        account: &str,
        except: Option<(&str, &str)>,
    ) -> Result<u64, ServiceError> {
        let mut total = 0;
        for e in self.registry.of(account) {
            if !e.kept || Some((e.environment.as_str(), e.name.as_str())) == except {
                continue;
            }
            match self.kept_bytes(&e) {
                Ok(bytes) => total += bytes,
                // Deleted since `of`: its bytes are no longer the account's.
                Err(_)
                    if self
                        .registry
                        .get(account, &e.environment, &e.name)
                        .is_none() => {}
                Err(err) => return Err(err),
            }
        }
        Ok(total)
    }

    /// What the saved state of `entry` takes on the host: its snapshot file's length and its
    /// data disk's allocated bytes. It opens no profile. A kept sandbox always has a saved state,
    /// so a failed measurement is an error, never 0. Finding the disk reads the whole snapshot,
    /// so a size is measured again only when the snapshot file changes; a failure is not kept.
    fn kept_bytes(&self, entry: &Entry) -> Result<u64, ServiceError> {
        let key = (entry.owner_key(), entry.name.clone());
        if let Some(size) = lock(&self.sizes).get(&key)
            && stamp(&size.snapshot) == Some(size.stamp)
        {
            return Ok(size.bytes);
        }
        // No public call gives them; the library's file hooks find the disk as a restore does.
        let save_dir = self.profiles.save_dir(&entry.profile);
        let measured = wasmkernel_sandbox::testing::saved_disk(&save_dir, &key.0, &entry.name)
            .and_then(|disk| {
                let snapshot = disk.with_file_name(format!("{}{SNAPSHOT_SUFFIX}", entry.name));
                let stamp = stamp(&snapshot)?;
                let disk_bytes = wasmkernel_sandbox::testing::allocated_bytes(&disk).ok()?;
                Some(Size {
                    bytes: stamp.0 + disk_bytes,
                    snapshot,
                    stamp,
                })
            });
        let mut sizes = lock(&self.sizes);
        match measured {
            Some(size) => {
                let bytes = size.bytes;
                sizes.insert(key, size);
                Ok(bytes)
            }
            None => {
                sizes.remove(&key);
                Err(ServiceError::Internal(format!(
                    "the kept bytes of sandbox {} of account {} environment {} were not \
                     measured in {}",
                    entry.name,
                    entry.account,
                    entry.environment,
                    save_dir.display()
                )))
            }
        }
    }
}

/// When a temporary sandbox goes unless it is used: its idle time after its last use, at most
/// `max_age` after its creation. None when kept.
fn expires_at(entry: &Entry, max_age: Option<Duration>) -> Option<SystemTime> {
    if entry.kept {
        return None;
    }
    let idle = entry.last_used.checked_add(entry.idle);
    let age = max_age.and_then(|age| entry.created_at.checked_add(age));
    [idle, age].into_iter().flatten().min()
}

/// A file's length and change time; a save writes a new snapshot file.
fn stamp(path: &Path) -> Option<(u64, SystemTime)> {
    let meta = fs::metadata(path).ok().filter(|m| m.is_file())?;
    Some((meta.len(), meta.modified().ok()?))
}

fn over_kept_bytes(bytes: u64, plan: &Plan) -> ServiceError {
    ServiceError::Quota(format!(
        "the account's kept sandboxes take {bytes} bytes, over the plan's cap of {} bytes",
        plan.max_kept_bytes
    ))
}

fn keeping_over(name: &str, bytes: u64, plan: &Plan) -> ServiceError {
    ServiceError::Quota(format!(
        "keeping {name} would make the kept sandboxes take {bytes} bytes, over the plan's cap \
         of {} bytes",
        plan.max_kept_bytes
    ))
}

/// Removes `<state_dir>/profiles/*/saves/v1/live`: no machine outlives its process, and a
/// profile that is not opened again would keep its live disks.
fn clear_live_disks(state_dir: &Path) {
    let Ok(profiles) = fs::read_dir(state_dir.join("profiles")) else {
        return;
    };
    for profile in profiles.flatten() {
        let live = profile.path().join("saves").join("v1").join("live");
        if let Err(e) = fs::remove_dir_all(&live)
            && e.kind() != io::ErrorKind::NotFound
        {
            eprintln!(
                "wasmkernel-server: warning: the live disks in {} were not removed: {e}",
                live.display()
            );
        }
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
        let a = &Caller::from_account(&cfg.accounts[0], &cfg);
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
    fn a_registry_that_does_not_parse_refuses_creates_before_any_start() {
        let (_, mut cfg) = service("bad-registry");
        cfg.kernel_sets
            .insert(cfg.kernel_set.clone(), cfg.state_dir.join("no-set"));
        std::fs::create_dir_all(&cfg.state_dir).unwrap();
        let registry = cfg.state_dir.join("registry.json");
        std::fs::write(&registry, b"{ not json").unwrap();
        let svc = Service::start(cfg.clone(), Arc::new(ManualClock::default()));
        let a = &Caller::from_account(&cfg.accounts[0], &cfg);
        let e = svc.create(a, Requested::default()).unwrap_err();
        assert!(
            matches!(&e, ServiceError::Internal(t) if t.contains("registry")),
            "{e:?}"
        );
        assert!(svc.list(a).unwrap().is_empty());
        assert_eq!(std::fs::read(&registry).unwrap(), b"{ not json");
        assert!(!cfg.state_dir.join("profiles").exists());
        let _ = std::fs::remove_dir_all(&cfg.state_dir);
    }

    #[test]
    fn a_start_removes_every_live_disk_and_keeps_saved_states() {
        let (_, cfg) = service("start");
        let saves = cfg.state_dir.join("profiles/0123456789abcdef/saves/v1");
        std::fs::create_dir_all(saves.join("live/o")).unwrap();
        std::fs::write(saves.join("live/o/x.1.kwdisk"), b"d").unwrap();
        std::fs::create_dir_all(saves.join("w/o")).unwrap();
        std::fs::write(saves.join("w/o/x.kwsnap.zst"), b"s").unwrap();
        Service::start(cfg.clone(), Arc::new(ManualClock::default()));
        assert!(!saves.join("live").exists());
        assert!(saves.join("w/o/x.kwsnap.zst").exists());
        let _ = std::fs::remove_dir_all(&cfg.state_dir);
    }

    #[test]
    fn a_kept_size_that_cannot_be_measured_fails_the_request_and_never_counts_as_0() {
        let (_, mut cfg) = service("unmeasured");
        cfg.kernel_sets
            .insert(cfg.kernel_set.clone(), cfg.state_dir.join("no-set"));
        let svc = Service::new(cfg.clone(), Arc::new(ManualClock::default()));
        let a = &Caller::from_account(&cfg.accounts[0], &cfg);
        let plan = &cfg.plans[&a.plan];
        let granted = settings::grant(&Requested::default(), plan, &cfg.templates).unwrap();
        // The kept entry k has no saved state, so its size cannot be measured.
        for (name, kept) in [("k", true), ("t", false)] {
            let entry = Entry {
                account: a.account.clone(),
                environment: a.environment.clone(),
                host: LOCAL_HOST.into(),
                plan: a.plan.clone(),
                name: name.into(),
                profile: ProfileKey::new(&granted, &cfg.kernel_set),
                kept,
                created_at: SystemTime::UNIX_EPOCH,
                last_used: SystemTime::UNIX_EPOCH,
                idle: granted.idle,
            };
            svc.registry
                .reserve(&a.account, &a.environment, name)
                .unwrap()
                .commit(entry)
                .unwrap();
        }
        let unmeasured = |e: ServiceError| {
            matches!(&e, ServiceError::Internal(t) if t.contains("kept bytes of sandbox k"))
                .then_some(())
                .ok_or(e)
        };
        let keep = Requested {
            keep: true,
            ..Default::default()
        };
        unmeasured(svc.create(a, keep).unwrap_err()).unwrap();
        unmeasured(svc.keep(a, "t").unwrap_err()).unwrap();
        unmeasured(svc.keep(a, "k").unwrap_err()).unwrap();
        unmeasured(svc.account_view(a).unwrap_err()).unwrap();
        // Each failed before any start.
        assert!(!cfg.state_dir.join("profiles").exists());
        assert!(!svc.show(a, "t").unwrap().keep);
        let _ = std::fs::remove_dir_all(&cfg.state_dir);
    }

    #[test]
    fn kept_caps_count_every_environment() {
        let (_, mut cfg) = service("kept-envs");
        cfg.kernel_sets
            .insert(cfg.kernel_set.clone(), cfg.state_dir.join("no-set"));
        let x = Caller {
            environment: "x".into(),
            ..Caller::from_account(&cfg.accounts[0], &cfg)
        };
        let y = Caller {
            environment: "y".into(),
            ..x.clone()
        };
        let plan = &cfg.plans[&x.plan];
        let granted = settings::grant(&Requested::default(), plan, &cfg.templates).unwrap();
        // x has a kept `same` (no saved state, so measuring it fails); y a temporary `same`.
        let entries = [(&x, true), (&y, false)].map(|(c, kept)| Entry {
            account: c.account.clone(),
            environment: c.environment.clone(),
            host: LOCAL_HOST.into(),
            plan: c.plan.clone(),
            name: "same".into(),
            profile: ProfileKey::new(&granted, &cfg.kernel_set),
            kept,
            created_at: SystemTime::UNIX_EPOCH,
            last_used: SystemTime::UNIX_EPOCH,
            idle: granted.idle,
        });
        let with_max_kept = |max_kept: u32| {
            let mut cfg = cfg.clone();
            cfg.state_dir = cfg.state_dir.join(max_kept.to_string());
            cfg.plans.get_mut("dev").unwrap().max_kept = max_kept;
            let svc = Service::new(cfg, Arc::new(ManualClock::default()));
            for entry in entries.clone() {
                let (account, environment) = (entry.account.clone(), entry.environment.clone());
                svc.registry
                    .reserve(&account, &environment, "same")
                    .unwrap()
                    .commit(entry)
                    .unwrap();
            }
            svc
        };
        let keep = || Requested {
            keep: true,
            ..Default::default()
        };

        // The count: x's kept sandbox takes the plan's one place, for y too.
        let svc = with_max_kept(1);
        let count = "the account would have 2 kept sandboxes, over the plan's cap of 1";
        let quota = ServiceError::Quota(count.into());
        assert_eq!(svc.keep(&y, "same").unwrap_err(), quota);
        assert_eq!(svc.create(&y, keep()).unwrap_err(), quota);
        assert!(!svc.show(&y, "same").unwrap().keep);
        drop(svc);

        // The bytes: keeping y's `same` counts x's `same`, which only the name shares.
        let svc = with_max_kept(5);
        let e = svc.keep(&y, "same").unwrap_err();
        assert!(
            matches!(&e, ServiceError::Internal(t)
                if t.contains("kept bytes of sandbox same of account test-a environment x")),
            "{e:?}"
        );
        // Each failed before any start.
        for max_kept in ["1", "5"] {
            assert!(!cfg.state_dir.join(max_kept).join("profiles").exists());
        }
        let _ = std::fs::remove_dir_all(&cfg.state_dir);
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
        let a = &Caller::from_account(&cfg.accounts[0], &cfg);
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
        let a = Caller::from_account(&cfg.accounts[0], &cfg);
        let e = svc.run(&a, "nope", req).unwrap_err();
        assert!(
            matches!(&e, ServiceError::BadName(t) if t.contains("1A")),
            "{e:?}"
        );
        assert!(is_shell_name("_a1") && !is_shell_name("a-b") && !is_shell_name(""));
    }

    #[test]
    fn expiry_is_the_idle_time_after_the_last_use_within_the_age() {
        let (svc, _) = service("expiry");
        let t0 = SystemTime::UNIX_EPOCH + Duration::from_secs(1_000_000);
        let mut entry = Entry {
            account: "test-a".into(),
            environment: "default".into(),
            host: LOCAL_HOST.into(),
            plan: String::new(),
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
        let v = svc.view(entry.clone(), StateView::Running);
        assert_eq!(v.expires_at, Some(t0 + Duration::from_secs(1800)));
        assert_eq!(v.idle_minutes, 30);
        // Used late in its life: the age (86400 s) of its account's plan comes first.
        entry.last_used = t0 + Duration::from_secs(86_000);
        let age = Some(t0 + Duration::from_secs(86_400));
        assert_eq!(svc.view(entry.clone(), StateView::Running).expires_at, age);
        // A token's account is in no [[accounts]] table: its entry's plan gives the age.
        let token = Entry {
            account: "golem-acct".into(),
            plan: "dev".into(),
            ..entry.clone()
        };
        assert_eq!(svc.view(token.clone(), StateView::Running).expires_at, age);
        let unknown = Entry {
            plan: "gone".into(),
            ..token
        };
        let idle = Some(t0 + Duration::from_secs(86_000 + 1800));
        assert_eq!(svc.view(unknown, StateView::Running).expires_at, idle);
        entry.kept = true;
        assert_eq!(svc.view(entry, StateView::Running).expires_at, None);
    }

    #[test]
    fn a_long_blocked_host_is_cut() {
        assert_eq!(cut("example.com".into()), "example.com");
        assert_eq!(cut("a".repeat(300)).len(), 253);
        let wide = "é".repeat(200);
        assert!(cut(wide).len() <= 253);
    }
}
