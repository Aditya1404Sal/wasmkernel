// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The machines of this process: one library `Sandboxes` per profile, with one owner per owner
//! key in it, the egress table their policy reads, the log of what it refused, and the sizes of
//! the saved states. Calls block.

use std::collections::HashMap;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, MutexGuard};
use std::time::{Duration, Instant, SystemTime};

use wasmkernel_sandbox::{
    Cmd, Error as LibError, Exit, Info, Limit, Limits, Opened, Owner, Sandbox, State, StateView,
    Who,
};

use crate::archive::{self, ARCHIVE_TAR_LIMIT, ArchiveError};
use crate::caller;
use crate::clock::Clock;
use crate::config::{Network, ServerConfig};
use crate::egress::Refusals;
use crate::egress_table::EgressTable;
use crate::guest_http::{self, Bounded, GuestHttpError, HTTP_BODY_CAP, HttpAnswer, HttpCall};
use crate::machines::{Machines, Place, Started};
use crate::names;
use crate::profiles::{Bases, ProfileKey, Profiles, Using};
use crate::registry::LOCAL_HOST;
use crate::service::{MAX_FILE_BYTES, RunRequest, RunResult, ServiceError, not_found};

/// The library's file of a saved state: `<name>` and this, beside its data disk.
const SNAPSHOT_SUFFIX: &str = ".kwsnap.zst";

/// The one host of a process that runs every sandbox itself.
pub struct LocalMachines {
    refusals: Refusals,
    table: EgressTable,
    profiles: Profiles,
    /// Kept bytes by (owner key, name), good while the snapshot file stays the same.
    sizes: Mutex<HashMap<(String, String), Size>>,
    boot: String,
}

/// The kept bytes of a saved state, measured when its snapshot file had `stamp`.
struct Size {
    snapshot: PathBuf,
    stamp: (u64, SystemTime),
    bytes: u64,
}

/// An owner in an open profile and what its `list` shows.
type Listed = Option<(Owner, Vec<Info>)>;

fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(|e| e.into_inner())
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
        // Outside `start`, a missing base means nothing to restore.
        LibError::NoBase(_) => ended(name, "it has no saved state to restore"),
        other => ServiceError::Internal(format!("sandbox {name}: {other}")),
    }
}

/// The answer for a sandbox whose entry goes.
fn ended(name: &str, why: &str) -> ServiceError {
    ServiceError::Ended(format!("sandbox {name}: {why}"))
}

/// The error of a call on a found sandbox. A temporary one whose machine ended is `Ended`; a kept
/// one starts again from its last save on its next call.
fn failed(kept: bool, name: &str, e: LibError) -> ServiceError {
    match e {
        LibError::SandboxEnded(_) if kept => ServiceError::Busy(format!(
            "sandbox {name} ended; its next call starts it again from its last save"
        )),
        LibError::SandboxEnded(why) => ended(name, &why),
        e => from_library(e, name),
    }
}

impl LocalMachines {
    /// One `Refusals` and one egress table serve every profile.
    pub fn new(cfg: Arc<ServerConfig>, clock: Arc<dyn Clock>) -> LocalMachines {
        LocalMachines::with_bases(cfg, clock, Bases::Own)
    }

    fn with_bases(cfg: Arc<ServerConfig>, clock: Arc<dyn Clock>, bases: Bases) -> LocalMachines {
        let refusals = Refusals::new();
        let table = EgressTable::new();
        let profiles = Profiles::new(cfg, bases, refusals.clone(), table.clone(), clock);
        LocalMachines {
            refusals,
            table,
            profiles,
            sizes: Mutex::new(HashMap::new()),
            boot: names::random_hex(8),
        }
    }

    /// The machines of a new process. No machine outlives its process: every live disk goes
    /// first.
    pub fn start(cfg: Arc<ServerConfig>, clock: Arc<dyn Clock>) -> LocalMachines {
        clear_live_disks(&cfg.state_dir);
        LocalMachines::new(cfg, clock)
    }

    /// `start` for a pod's worker: the bases and the cache are the supervisor's, in `shared`,
    /// and a `start` with no base answers `NoBase`.
    pub fn start_shared(
        cfg: Arc<ServerConfig>,
        clock: Arc<dyn Clock>,
        shared: PathBuf,
    ) -> LocalMachines {
        clear_live_disks(&cfg.state_dir);
        LocalMachines::with_bases(cfg, clock, Bases::Shared(shared))
    }

    /// The profiles the sandboxes run in.
    pub fn profiles(&self) -> &Profiles {
        &self.profiles
    }

    /// The lists the service sent with `set_egress`, which every profile's policy reads.
    pub fn egress_table(&self) -> &EgressTable {
        &self.table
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

    /// A handle on the sandbox `name` and a hold on its profile. A live or suspended one is used
    /// as it is; one not live here (its profile was closed, or a kept one ended) is restored from
    /// its saved state. A temporary with nothing left of it is `Ended`.
    fn find(&self, at: &Place, name: &str, kept: bool) -> Result<(Sandbox, Using), ServiceError> {
        let found = self.holding(&at.profile, &at.owner_key, name, |owner| {
            let handle = owner.named(name);
            match handle.state() {
                Ok(State::Ended(_)) if !kept => Ok(None),
                Ok(State::Ended(_)) | Err(LibError::NoSuchSandbox) => owner.open(name).map(Some),
                Ok(_) => Ok(Some(handle)),
                Err(e) => Err(e),
            }
        })?;
        match found {
            (None, _) => Err(ended(name, "its machine ended")),
            // A new machine from the base is not the sandbox the entry names; the entry's end
            // closes it.
            (Some(sandbox), _) if sandbox.opened() == Some(Opened::Fresh) => {
                Err(ended(name, "it has no saved state to restore"))
            }
            (Some(sandbox), profile) => Ok((sandbox, profile)),
        }
    }

    /// `op` on the sandbox `name`. When the machine of a kept sandbox ended under it, the
    /// sandbox is found again, restored from its last save, and `op` runs once more. Not for a
    /// command, which must never run twice.
    fn on_sandbox<T>(
        &self,
        at: &Place,
        name: &str,
        kept: bool,
        mut op: impl FnMut(&Sandbox) -> Result<T, LibError>,
    ) -> Result<(Result<T, LibError>, Using), ServiceError> {
        let (sandbox, profile) = self.find(at, name, kept)?;
        let done = op(&sandbox);
        if !(kept && matches!(done, Err(LibError::SandboxEnded(_)))) {
            return Ok((done, profile));
        }
        drop(profile);
        let (sandbox, profile) = self.find(at, name, kept)?;
        Ok((op(&sandbox), profile))
    }
}

impl Machines for LocalMachines {
    fn boot_id(&self, _host: &str) -> Result<String, ServiceError> {
        Ok(self.boot.clone())
    }

    fn new_host(&self) -> String {
        LOCAL_HOST.to_string()
    }

    fn hosts(&self) -> Vec<String> {
        vec![LOCAL_HOST.to_string()]
    }

    fn synced(&self, _host: &str, _boot_id: &str) -> Result<(), ServiceError> {
        Ok(())
    }

    fn start(&self, at: &Place, name: &str) -> Result<Started, ServiceError> {
        let started = self.with_owner(
            &at.profile,
            &at.owner_key,
            name,
            |owner| match start_fresh(owner, name) {
                Err(LibError::NoBase(_)) => Ok(None),
                done => done.map(Some),
            },
        )?;
        started.ok_or_else(|| ServiceError::NoBase(at.profile.canonical()))
    }

    fn run(
        &self,
        at: &Place,
        name: &str,
        kept: bool,
        req: RunRequest,
        limit: Duration,
    ) -> Result<RunResult, ServiceError> {
        let mut cmd = Cmd::new(req.script);
        if !req.as_user {
            cmd = cmd.root();
        }
        if let Some(cwd) = req.cwd {
            cmd = cmd.cwd(cwd);
        }
        for (key, value) in req.env {
            cmd = cmd.env(key, value);
        }
        if !req.stdin.is_empty() {
            cmd = cmd.stdin(req.stdin);
        }
        let (sandbox, _profile) = self.find(at, name, kept)?;
        // Wall time, as the policy stamps each refusal.
        let mark = SystemTime::now();
        let started = Instant::now();
        let out = sandbox.run(cmd, Limits::time(limit));
        let duration = started.elapsed();
        // No second try when the machine ended: the command may have run.
        let out = out.map_err(|e| failed(kept, name, e))?;
        Ok(RunResult {
            exit: out.exit,
            stdout: out.stdout,
            stderr: out.stderr,
            truncated: out.truncated,
            duration,
            blocked: self.refusals.since(&at.owner_key, name, mark),
        })
    }

    fn write_file(
        &self,
        at: &Place,
        name: &str,
        kept: bool,
        path: &str,
        bytes: &[u8],
    ) -> Result<(), ServiceError> {
        let (done, _) =
            self.on_sandbox(at, name, kept, |sb| sb.write_file(path, bytes, Who::Root))?;
        done.map_err(|e| failed(kept, name, e))
    }

    fn read_file(
        &self,
        at: &Place,
        name: &str,
        kept: bool,
        path: &str,
    ) -> Result<Vec<u8>, ServiceError> {
        let (done, _) = self.on_sandbox(at, name, kept, |sb| sb.read_file(path, Who::Root))?;
        done.map_err(|e| failed(kept, name, e))
    }

    fn fork(&self, at: &Place, name: &str, kept: bool, child: &str) -> Result<(), ServiceError> {
        let (forked, _) = self.on_sandbox(at, name, kept, |sb| sb.fork(child))?;
        match forked {
            Ok(_) => Ok(()),
            // The library refuses a child name that is open or has a saved state with `Busy`
            // naming the child; that is a taken name, not a busy parent.
            Err(LibError::Busy(why))
                if why == format!("{child} is open")
                    || why == format!("{child} has a saved state") =>
            {
                Err(ServiceError::NameTaken(format!(
                    "a sandbox named {child} already exists"
                )))
            }
            Err(e) => Err(failed(kept, name, e)),
        }
    }

    fn save(&self, at: &Place, name: &str, kept: bool) -> Result<u64, ServiceError> {
        let (saved, _) = self.on_sandbox(at, name, kept, |sb| sb.save())?;
        saved.map_err(|e| failed(kept, name, e))
    }

    fn http(
        &self,
        at: &Place,
        name: &str,
        kept: bool,
        call: HttpCall,
    ) -> Result<HttpAnswer, ServiceError> {
        let (port, deadline) = (call.port, Instant::now() + call.timeout);
        let (connected, _profile) = self.on_sandbox(at, name, kept, |sb| {
            match deadline.checked_duration_since(Instant::now()) {
                Some(left) if !left.is_zero() => sb.connect(port, left),
                _ => Err(LibError::ConnectTimedOut(port, call.timeout)),
            }
        })?;
        let mut stream = match connected {
            Ok(stream) => stream,
            Err(LibError::ConnectRefused(_)) => {
                return Err(ServiceError::NothingListens(format!(
                    "nothing listens on port {port} in sandbox {name}"
                )));
            }
            Err(LibError::ConnectTimedOut(_, after)) => {
                return Err(ServiceError::TimedOut(format!(
                    "connecting to port {port} in sandbox {name} timed out after {} ms",
                    after.as_millis()
                )));
            }
            Err(e) => return Err(failed(kept, name, e)),
        };
        let bounded = &mut Bounded::new(&mut stream, deadline);
        let answer = guest_http::exchange(bounded, &call, deadline, HTTP_BODY_CAP);
        // Closed before the call returns, so a later keep or fork never saves it open.
        drop(stream);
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

    fn put_archive(
        &self,
        at: &Place,
        name: &str,
        kept: bool,
        path: &str,
        tar: &[u8],
        as_root: bool,
        limit: Duration,
    ) -> Result<(u32, u64), ServiceError> {
        let target = archive::guest_path(path).map_err(ServiceError::BadName)?;
        let counted = archive::files(tar)?;
        let (sandbox, _profile) = self.find(at, name, kept)?;
        let unpacked = archive::unpack(&sandbox, tar, &target, as_root, limit);
        let out = unpacked.map_err(|e| failed(kept, name, e))?;
        match out.exit {
            Exit::Status(0) => Ok(counted),
            Exit::TimedOut => Err(ServiceError::TimedOut(format!(
                "unpacking the archive at {path} in sandbox {name} took over the plan's {} s",
                limit.as_secs()
            ))),
            exit => Err(ServiceError::File(archive::failure(&out.stderr, exit))),
        }
    }

    fn get_archive(
        &self,
        at: &Place,
        name: &str,
        kept: bool,
        path: &str,
        limit: Duration,
    ) -> Result<(Vec<u8>, u32), ServiceError> {
        let target = archive::guest_path(path).map_err(ServiceError::BadName)?;
        let (sandbox, _profile) = self.find(at, name, kept)?;
        let packed = archive::pack(&sandbox, &target, limit);
        let packed = packed.map_err(|e| failed(kept, name, e))?;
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

    fn end(&self, at: &Place, name: &str) -> Result<(), ServiceError> {
        self.with_owner(&at.profile, &at.owner_key, name, |owner| {
            match owner.named(name).close() {
                Ok(()) | Err(LibError::NoSuchSandbox) => {}
                Err(e) => return Err(e),
            }
            match owner.delete_saved(name) {
                Ok(()) | Err(LibError::NoSavedState) => Ok(()),
                Err(e) => Err(e),
            }
        })?;
        self.refusals.forget(&at.owner_key, name);
        lock(&self.sizes).remove(&(at.owner_key.clone(), name.to_string()));
        Ok(())
    }

    /// As the library has them, without opening a profile: one that is not open rests on disk,
    /// and so does each of an owner whose list fails (logged).
    fn states(&self, at: &Place, names: &[String]) -> Vec<StateView> {
        let infos = self
            .profiles
            .peek(&at.profile, &at.owner_key)
            .and_then(|owner| match owner.list() {
                Ok(infos) => Some(infos),
                Err(e) => {
                    let (account, environment) = caller::split_owner_key(&at.owner_key);
                    eprintln!(
                        "wasmkernel-server: warning: the sandboxes of account {account} \
                         environment {environment} in profile {} were not listed: {e}",
                        at.profile.id()
                    );
                    None
                }
            });
        names
            .iter()
            .map(|name| match &infos {
                None => StateView::Suspended,
                Some(infos) => {
                    infos
                        .iter()
                        .find(|info| info.name == *name)
                        .map_or(StateView::Ended, |info| match info.state {
                            StateView::SavedOnly => StateView::Suspended,
                            other => other,
                        })
                }
            })
            .collect()
    }

    /// Its snapshot file's length and its data disk's allocated bytes. It opens no profile.
    /// Finding the disk reads the whole snapshot, so a size is measured again only when the
    /// snapshot file changes; a failure is not kept.
    fn kept_bytes(&self, at: &Place, name: &str) -> Result<u64, ServiceError> {
        let key = (at.owner_key.clone(), name.to_string());
        if let Some(size) = lock(&self.sizes).get(&key)
            && stamp(&size.snapshot) == Some(size.stamp)
        {
            return Ok(size.bytes);
        }
        // No public call gives them; the library's file hooks find the disk as a restore does.
        let save_dir = self.profiles.save_dir(&at.profile);
        let measured =
            wasmkernel_sandbox::testing::saved_disk(&save_dir, &key.0, name).and_then(|disk| {
                let snapshot = disk.with_file_name(format!("{name}{SNAPSHOT_SUFFIX}"));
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
                let (account, environment) = caller::split_owner_key(&at.owner_key);
                Err(ServiceError::Internal(format!(
                    "the kept bytes of sandbox {name} of account {account} environment \
                     {environment} were not measured in {}",
                    save_dir.display()
                )))
            }
        }
    }

    fn set_egress(
        &self,
        _host: &str,
        owner_key: &str,
        network: Network,
        hosts: &[String],
    ) -> Result<(), ServiceError> {
        self.table.set(owner_key, network, hosts);
        Ok(())
    }

    fn close_idle(&self, older_than: Duration) {
        self.profiles.close_idle(older_than);
    }

    /// One `list` per owner in an open profile; no profile is opened. An owner whose list fails
    /// has none running (logged).
    fn save_running_kept(&self, kept: &[(Place, String)]) {
        let mut lists: HashMap<(&ProfileKey, &str), Listed> = HashMap::new();
        for (at, name) in kept {
            let (account, environment) = caller::split_owner_key(&at.owner_key);
            let listed = lists
                .entry((&at.profile, at.owner_key.as_str()))
                .or_insert_with(|| {
                    let owner = self.profiles.peek(&at.profile, &at.owner_key)?;
                    match owner.list() {
                        Ok(infos) => Some((owner, infos)),
                        Err(e) => {
                            eprintln!(
                                "wasmkernel-server: warning: the sandboxes of account {account} \
                                 environment {environment} in profile {} were not listed: {e}",
                                at.profile.id()
                            );
                            None
                        }
                    }
                });
            let Some((owner, infos)) = listed else {
                continue;
            };
            if !infos
                .iter()
                .any(|i| i.name == *name && i.state == StateView::Running)
            {
                continue;
            }
            if let Err(e) = owner.named(name).save() {
                eprintln!(
                    "wasmkernel-server: warning: the kept sandbox {name} of account {account} \
                     environment {environment} was not saved at shutdown: {e}"
                );
            }
        }
    }

    fn shutdown(&self) {
        self.profiles.shutdown();
    }
}

/// A file's length and change time; a save writes a new snapshot file.
fn stamp(path: &Path) -> Option<(u64, SystemTime)> {
    let meta = fs::metadata(path).ok().filter(|m| m.is_file())?;
    Some((meta.len(), meta.modified().ok()?))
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

/// Starts `name` fresh. A live machine under the name (a deleted or never-answered sandbox) is
/// closed without a save and the start is made again; a saved state is a leftover, whose
/// restored machine is closed.
fn start_fresh(owner: &Owner, name: &str) -> Result<Started, LibError> {
    let close = |sandbox: &Sandbox| match sandbox.close() {
        Ok(()) | Err(LibError::NoSuchSandbox) => Ok(()),
        Err(e) => Err(e),
    };
    let sandbox = owner.open(name)?;
    match sandbox.opened() {
        Some(Opened::Fresh) => return Ok(Started::Fresh),
        Some(Opened::Restored) => {
            close(&sandbox)?;
            return Ok(Started::Leftover);
        }
        _ => close(&sandbox)?,
    }
    let again = owner.open(name)?;
    if again.opened() == Some(Opened::Fresh) {
        return Ok(Started::Fresh);
    }
    let _ = close(&again);
    Err(LibError::Other(format!(
        "{name} did not start fresh once a leftover machine was closed"
    )))
}

#[cfg(test)]
mod tests {
    use super::*;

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
        assert!(matches!(
            map(LibError::NoBase("0a".into())),
            ServiceError::Ended(_)
        ));
        // The rest is internal, and its text, which can name host paths, is not shown.
        let e = map(LibError::RestoreFailed("/Users/x/saves/v1 is gone".into()));
        assert!(matches!(&e, ServiceError::Internal(t) if t.contains("/Users/x")));
        assert_eq!(e.to_string(), "internal error");
        assert!(matches!(
            map(LibError::Other("y".into())),
            ServiceError::Internal(_)
        ));
    }
}
