// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Profiles: one library `Sandboxes` per set of sandbox settings, made on first use, with one
//! owner per (account, environment) in it, found by its owner key.

use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex, MutexGuard};
use std::time::{Duration, SystemTime};

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use wasmkernel_sandbox::{
    Config, Egress, Error as LibError, HostLimits, Idle, IdleAction, KernelSet, Kernels, Owner,
    OwnerSpec, Sandboxes,
};

use crate::caller;
use crate::clock::Clock;
use crate::config::ServerConfig;
use crate::egress::{self, Refusals, Rule};
use crate::egress_table::EgressTable;
use crate::service::ServiceError;
use crate::settings::Granted;

/// An idle sandbox is suspended to disk after this.
const IDLE_SUSPEND: Duration = Duration::from_secs(300);
/// The longest command time limit the settings allow.
const MAX_TIME_LIMIT: Duration = Duration::from_secs(30 * 60);

/// How a sandbox's guest code runs. v1 has one way; the native lane adds another.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum CpuEngine {
    Default,
}

/// What makes one profile: sandboxes with the same key share a `Sandboxes`.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub struct ProfileKey {
    pub template: String,
    pub cpus: u32,
    pub memory_mib: u64,
    pub disk_mib: u32,
    pub kernel_set: String,
    pub cpu_engine: CpuEngine,
}

impl ProfileKey {
    pub fn new(granted: &Granted, kernel_set: &str) -> ProfileKey {
        ProfileKey {
            template: granted.template.clone(),
            cpus: granted.cpus,
            memory_mib: granted.memory_mib,
            disk_mib: granted.disk_mib,
            kernel_set: kernel_set.to_string(),
            cpu_engine: CpuEngine::Default,
        }
    }

    /// One `key value` line per field, in a fixed order. Its hash names the profile's folder:
    /// a change here leaves every kept sandbox behind.
    pub fn canonical(&self) -> String {
        let engine = match self.cpu_engine {
            CpuEngine::Default => "default",
        };
        format!(
            "template {}\ncpus {}\nmemory_mib {}\ndisk_mib {}\nkernel_set {}\ncpu_engine {}\n",
            self.template, self.cpus, self.memory_mib, self.disk_mib, self.kernel_set, engine
        )
    }

    /// The key whose `canonical` text is `text`.
    pub fn from_canonical(text: &str) -> Option<ProfileKey> {
        fn value<'a>(line: &'a str, name: &str) -> Option<&'a str> {
            line.strip_prefix(name)?.strip_prefix(' ')
        }
        let lines: Vec<&str> = text.strip_suffix('\n')?.split('\n').collect();
        let [template, cpus, memory, disk, set, engine] = lines.as_slice() else {
            return None;
        };
        let key = ProfileKey {
            template: value(template, "template")?.to_string(),
            cpus: value(cpus, "cpus")?.parse().ok()?,
            memory_mib: value(memory, "memory_mib")?.parse().ok()?,
            disk_mib: value(disk, "disk_mib")?.parse().ok()?,
            kernel_set: value(set, "kernel_set")?.to_string(),
            cpu_engine: match value(engine, "cpu_engine")? {
                "default" => CpuEngine::Default,
                _ => return None,
            },
        };
        (key.canonical() == text).then_some(key)
    }

    /// The first 16 hex digits of the SHA-256 of `canonical`.
    pub fn id(&self) -> String {
        Sha256::digest(self.canonical().as_bytes())[..8]
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect()
    }
}

/// The folders of a profile's library config.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Dirs {
    pub save_dir: PathBuf,
    pub cache_dir: PathBuf,
    /// None: the base is in `save_dir`.
    pub base_dir: Option<PathBuf>,
    pub build_base: bool,
}

/// Where a process's profiles get their bases and their compiled kernel.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Bases {
    /// Each base is built into its profile's save folder; the cache is `<state_dir>/cache`.
    Own,
    /// A pod's `<state_dir>/shared`, which its supervisor fills: read only here.
    Shared(PathBuf),
}

/// `<shared>/cache`, the compiled kernel the supervisor writes.
pub fn shared_cache(shared: &Path) -> PathBuf {
    shared.join("cache")
}

/// `<shared>/bases`, the library `base_dir` of the bases the supervisor installs.
pub fn shared_bases(shared: &Path) -> PathBuf {
    shared.join("bases")
}

/// The library config of the profile `key`, for a worker and for a builder alike.
pub fn profile_config(
    cfg: &ServerConfig,
    key: &ProfileKey,
    dirs: Dirs,
    egress: Egress,
) -> Result<Config, ServiceError> {
    let dir = cfg.kernel_sets.get(&key.kernel_set).ok_or_else(|| {
        ServiceError::Internal(format!(
            "kernel set {} is not in the config",
            key.kernel_set
        ))
    })?;
    let set = KernelSet::from_dir(dir)
        .map_err(|e| ServiceError::Internal(format!("kernel set {}: {e}", key.kernel_set)))?;
    let prepare = cfg.templates.get(&key.template).ok_or_else(|| {
        ServiceError::Internal(format!("template {} is not in the config", key.template))
    })?;
    Ok(Config {
        kernels: Kernels::Set(set),
        cpus: key.cpus,
        memory_mib: key.memory_mib,
        prepare: prepare.clone(),
        save_dir: Some(dirs.save_dir),
        base_dir: dirs.base_dir,
        build_base: dirs.build_base,
        cache_dir: Some(dirs.cache_dir),
        egress,
        limits: limits(cfg, key),
        idle: Idle {
            timeout: Some(IDLE_SUSPEND),
            action: IdleAction::Suspend,
        },
        data_disk_mib: Some(key.disk_mib),
        ..Config::default()
    })
}

struct Profile {
    sandboxes: Sandboxes,
    owners: Mutex<HashMap<String, Owner>>,
    /// Calls in the profile now (`Profiles::using`); `close_idle` leaves it open meanwhile.
    in_use: AtomicUsize,
}

impl Profile {
    fn owner(&self, owner_key: &str) -> Result<Owner, LibError> {
        if let Some(owner) = lock(&self.owners).get(owner_key) {
            return Ok(owner.clone());
        }
        let (account, environment) = caller::split_owner_key(owner_key);
        let made = self.sandboxes.owner(OwnerSpec {
            save_key: owner_key.to_string(),
            labels: vec![
                ("account".into(), account.into()),
                ("environment".into(), environment.into()),
            ],
        })?;
        // Another call may have made one meanwhile: the first stays, and the drop of this one
        // closes it (it holds no sandbox).
        let mut owners = lock(&self.owners);
        Ok(owners.entry(owner_key.to_string()).or_insert(made).clone())
    }
}

/// A call's hold on its profile; taken under the places' lock, so `close_idle` sees it.
struct Held(Arc<Profile>);

impl Drop for Held {
    fn drop(&mut self) {
        self.0.in_use.fetch_sub(1, Ordering::SeqCst);
    }
}

/// An owner in a profile, held open for one call.
pub struct Using {
    owner: Owner,
    _held: Held,
}

impl Using {
    pub fn owner(&self) -> &Owner {
        &self.owner
    }
}

enum Place {
    /// One call is making its `Sandboxes`; the others wait.
    Opening,
    /// `busy_at`: its last `owner` call, or the last `close_idle` that found a live sandbox.
    Open {
        profile: Arc<Profile>,
        busy_at: SystemTime,
    },
    /// Being shut down; a new one waits for its end, so two never share a save folder.
    Closing,
}

/// Every open profile of the service.
pub struct Profiles {
    cfg: Arc<ServerConfig>,
    bases: Bases,
    refusals: Refusals,
    table: EgressTable,
    clock: Arc<dyn Clock>,
    places: Mutex<HashMap<ProfileKey, Place>>,
    changed: Condvar,
    /// Set by `shutdown`, under the places' lock: no profile opens after it.
    shut: AtomicBool,
}

fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(|e| e.into_inner())
}

/// Removes an `Opening` place that its call left without a profile (an error or a panic).
struct OpeningGuard<'a> {
    profiles: &'a Profiles,
    key: &'a ProfileKey,
    armed: bool,
}

impl Drop for OpeningGuard<'_> {
    fn drop(&mut self) {
        if self.armed {
            let mut places = self.profiles.lock();
            if matches!(places.get(self.key), Some(Place::Opening)) {
                places.remove(self.key);
            }
            drop(places);
            self.profiles.changed.notify_all();
        }
    }
}

impl Profiles {
    /// The egress policy of every profile reads `table` and records in `refusals`.
    pub fn new(
        cfg: Arc<ServerConfig>,
        bases: Bases,
        refusals: Refusals,
        table: EgressTable,
        clock: Arc<dyn Clock>,
    ) -> Profiles {
        Profiles {
            cfg,
            bases,
            refusals,
            table,
            clock,
            places: Mutex::new(HashMap::new()),
            changed: Condvar::new(),
            shut: AtomicBool::new(false),
        }
    }

    fn lock(&self) -> MutexGuard<'_, HashMap<ProfileKey, Place>> {
        lock(&self.places)
    }

    /// `<state_dir>/profiles/<id>/saves`: each profile has its own, because a new `Sandboxes`
    /// clears the live disks in its save folder.
    pub fn save_dir(&self, key: &ProfileKey) -> PathBuf {
        self.cfg
            .state_dir
            .join("profiles")
            .join(key.id())
            .join("saves")
    }

    /// The owner of `owner_key` (`Caller::owner_key`) in the profile `key`, the profile made on
    /// first use. After `shutdown`, `ServerFull`.
    pub fn owner(&self, key: &ProfileKey, owner_key: &str) -> Result<Owner, ServiceError> {
        self.using(key, owner_key).map(|using| using.owner)
    }

    /// `owner`, with the profile held open until the returned value drops.
    pub fn using(&self, key: &ProfileKey, owner_key: &str) -> Result<Using, ServiceError> {
        // A profile closed between its lookup and the owner's making is made again.
        for _ in 0..3 {
            let held = self.open(key)?;
            match held.0.owner(owner_key) {
                Ok(owner) => return Ok(Using { owner, _held: held }),
                Err(LibError::OwnerClosed) => continue,
                Err(e) => return Err(ServiceError::Internal(format!("owner {owner_key}: {e}"))),
            }
        }
        Err(ServiceError::Internal(format!(
            "profile {} kept closing under owner {owner_key}",
            key.id()
        )))
    }

    /// The owner of `owner_key` when the profile is open and has one; it opens nothing.
    pub fn peek(&self, key: &ProfileKey, owner_key: &str) -> Option<Owner> {
        let profile = match self.lock().get(key) {
            Some(Place::Open { profile, .. }) => profile.clone(),
            _ => return None,
        };
        lock(&profile.owners).get(owner_key).cloned()
    }

    /// The profile `key`, made on first use, held for the caller.
    fn open(&self, key: &ProfileKey) -> Result<Held, ServiceError> {
        let mut places = self.lock();
        loop {
            if self.shut.load(Ordering::SeqCst) {
                return Err(ServiceError::ServerFull(
                    "the server is shutting down".into(),
                ));
            }
            match places.get_mut(key) {
                Some(Place::Open { profile, busy_at }) => {
                    *busy_at = self.clock.now();
                    return Ok(hold(profile));
                }
                Some(Place::Opening | Place::Closing) => {
                    places = self.changed.wait(places).unwrap_or_else(|e| e.into_inner());
                }
                None => break,
            }
        }
        places.insert(key.clone(), Place::Opening);
        drop(places);
        let mut guard = OpeningGuard {
            profiles: self,
            key,
            armed: true,
        };
        let sandboxes = Sandboxes::new(self.config(key)?).map_err(|e| {
            ServiceError::Internal(format!("profile {}: {e}", key.canonical().trim_end()))
        })?;
        let profile = Arc::new(Profile {
            sandboxes,
            owners: Mutex::new(HashMap::new()),
            in_use: AtomicUsize::new(0),
        });
        let busy_at = self.clock.now();
        let mut places = self.lock();
        let held = hold(&profile);
        places.insert(key.clone(), Place::Open { profile, busy_at });
        drop(places);
        guard.armed = false;
        self.changed.notify_all();
        Ok(held)
    }

    /// The library config of the profile `key`.
    pub(crate) fn config(&self, key: &ProfileKey) -> Result<Config, ServiceError> {
        let save_dir = self.save_dir(key);
        let dirs = match &self.bases {
            Bases::Own => Dirs {
                save_dir,
                cache_dir: self.cfg.state_dir.join("cache"),
                base_dir: None,
                build_base: true,
            },
            Bases::Shared(shared) => Dirs {
                save_dir,
                cache_dir: shared_cache(shared),
                base_dir: Some(shared_bases(shared)),
                build_base: false,
            },
        };
        let egress = egress::policy(Rule::new(self.table.clone()), self.refusals.clone());
        profile_config(&self.cfg, key, dirs, egress)
    }

    /// Shuts down each profile that has had no live sandbox, no call in it and no `owner` call
    /// for `older_than`. Its saved states stay; the next `owner` call makes it again.
    pub fn close_idle(&self, older_than: Duration) {
        let now = self.clock.now();
        let closing: Vec<(ProfileKey, Arc<Profile>)> = {
            let mut places = self.lock();
            let mut idle = Vec::new();
            for (key, place) in places.iter_mut() {
                let Place::Open { profile, busy_at } = place else {
                    continue;
                };
                // Counts kept in atomics: no lock, no machine call. A call in the profile (a base
                // build, a restore) has no live sandbox yet.
                if profile.in_use.load(Ordering::SeqCst) > 0 || profile.sandboxes.stats().live > 0 {
                    *busy_at = now;
                } else if now.duration_since(*busy_at).unwrap_or_default() >= older_than {
                    idle.push((key.clone(), profile.clone()));
                }
            }
            for (key, _) in &idle {
                places.insert(key.clone(), Place::Closing);
            }
            idle
        };
        self.close(closing);
    }

    /// Whether a profile is being made or closed, or has a live sandbox or a call in it.
    /// Suspended and saved sandboxes are not live.
    pub fn busy(&self) -> bool {
        self.lock().values().any(|place| match place {
            Place::Open { profile, .. } => {
                profile.in_use.load(Ordering::SeqCst) > 0 || profile.sandboxes.stats().live > 0
            }
            Place::Opening | Place::Closing => true,
        })
    }

    /// Shuts down every profile, also one being made or closed meanwhile; later calls answer
    /// `ServerFull`.
    pub fn shutdown(&self) {
        let closing: Vec<(ProfileKey, Arc<Profile>)> = {
            let mut places = self.lock();
            self.shut.store(true, Ordering::SeqCst);
            while places
                .values()
                .any(|p| matches!(p, Place::Opening | Place::Closing))
            {
                places = self.changed.wait(places).unwrap_or_else(|e| e.into_inner());
            }
            let open: Vec<(ProfileKey, Arc<Profile>)> = places
                .iter()
                .filter_map(|(key, place)| match place {
                    Place::Open { profile, .. } => Some((key.clone(), profile.clone())),
                    _ => None,
                })
                .collect();
            for (key, _) in &open {
                places.insert(key.clone(), Place::Closing);
            }
            open
        };
        self.close(closing);
    }

    /// Shuts the profiles down with no lock held, then frees their places.
    fn close(&self, closing: Vec<(ProfileKey, Arc<Profile>)>) {
        for (key, profile) in closing {
            profile.sandboxes.shutdown();
            self.lock().remove(&key);
            self.changed.notify_all();
        }
    }
}

/// Holds `profile` for a call; under the places' lock.
fn hold(profile: &Arc<Profile>) -> Held {
    profile.in_use.fetch_add(1, Ordering::SeqCst);
    Held(profile.clone())
}

/// The library's caps in one profile, set so that the plans' and the server's caps bind first.
fn limits(cfg: &ServerConfig, key: &ProfileKey) -> HostLimits {
    let most_live = cfg.plans.values().map(|p| p.max_live).max().unwrap_or(1);
    let most_kept = cfg.plans.values().map(|p| p.max_kept).max().unwrap_or(0);
    let per_owner = most_live.max(1) as usize;
    HostLimits {
        max_sandboxes: (cfg.server.max_cpus / key.cpus.max(1)).max(1) as usize,
        max_sandboxes_per_owner: per_owner,
        max_saved_per_owner: per_owner + most_kept as usize,
        max_time_limit: MAX_TIME_LIMIT,
        ..HostLimits::default()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::clock::SystemClock;
    use std::path::Path;
    use wasmkernel_sandbox::Egress;

    fn key() -> ProfileKey {
        ProfileKey {
            template: "python".into(),
            cpus: 2,
            memory_mib: 1024,
            disk_mib: 2048,
            kernel_set: "d972500+d7.1".into(),
            cpu_engine: CpuEngine::Default,
        }
    }

    #[test]
    fn the_profile_id_is_16_hex_of_the_canonical_text() {
        let k = key();
        assert_eq!(
            k.canonical(),
            "template python\ncpus 2\nmemory_mib 1024\ndisk_mib 2048\n\
             kernel_set d972500+d7.1\ncpu_engine default\n"
        );
        let full: String = Sha256::digest(k.canonical().as_bytes())
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect();
        assert_eq!(k.id(), full[..16]);
        // Pinned: the folder of every kept sandbox depends on it.
        assert_eq!(k.id(), "eab443056345b9dd");
        let mut other = key();
        other.disk_mib = 4096;
        assert_ne!(other.id(), k.id());
    }

    #[test]
    fn a_key_comes_back_from_its_canonical_text() {
        let k = key();
        assert_eq!(ProfileKey::from_canonical(&k.canonical()), Some(k.clone()));
        let text = k.canonical();
        for bad in [
            text.trim_end(),
            &text.replace("cpus 2", "cpus two"),
            &text.replace("cpu_engine default", "cpu_engine lane"),
            &format!("{text}extra 1\n"),
            &text.replace("cpus 2", "cpus 02"),
            "",
        ] {
            assert_eq!(ProfileKey::from_canonical(bad), None, "{bad:?}");
        }
    }

    /// A set folder's layout, which `KernelSet::from_dir` accepts; its files are empty.
    fn fake_set(dir: &Path) {
        std::fs::create_dir_all(dir).unwrap();
        let sums = format!(
            "{}  smp.wasm\n{}  alpine.erofs\n",
            "a".repeat(64),
            "b".repeat(64)
        );
        std::fs::write(dir.join("SHA256SUMS"), sums).unwrap();
        std::fs::write(dir.join("smp.wasm"), b"").unwrap();
        std::fs::write(dir.join("alpine.erofs"), b"").unwrap();
    }

    #[test]
    fn a_profile_has_its_own_save_folder_and_the_shared_cache() {
        let tmp = std::env::temp_dir().join(format!("wks-profiles-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tmp);
        fake_set(&tmp.join("set"));
        let text = include_str!("../config.example.toml");
        let mut cfg = ServerConfig::parse(text).unwrap();
        cfg.state_dir = tmp.join("state");
        cfg.kernel_sets
            .insert(cfg.kernel_set.clone(), tmp.join("set"));
        let with = |bases: Bases| {
            Profiles::new(
                Arc::new(cfg.clone()),
                bases,
                Refusals::new(),
                EgressTable::new(),
                Arc::new(SystemClock),
            )
        };
        let profiles = with(Bases::Own);
        let k = key();
        let c = profiles.config(&k).unwrap();
        let saves = tmp.join("state/profiles").join(k.id()).join("saves");
        assert_eq!(c.save_dir.as_deref(), Some(saves.as_path()));
        assert_eq!(c.cache_dir, Some(tmp.join("state/cache")));
        assert_eq!((c.base_dir.as_deref(), c.build_base), (None, true));
        // A worker's: the pod's shared cache and bases, which it only reads.
        let shared = with(Bases::Shared(tmp.join("pod/shared")));
        let w = shared.config(&k).unwrap();
        assert_eq!(w.save_dir, c.save_dir);
        assert_eq!(w.cache_dir, Some(tmp.join("pod/shared/cache")));
        let bases = tmp.join("pod/shared/bases");
        assert_eq!(
            (w.base_dir.as_deref(), w.build_base),
            (Some(&*bases), false)
        );
        assert_eq!(
            (c.cpus, c.memory_mib, c.data_disk_mib),
            (2, 1024, Some(2048))
        );
        assert_eq!(c.prepare, cfg.templates["python"]);
        assert_eq!(
            c.idle,
            Idle {
                timeout: Some(Duration::from_secs(300)),
                action: IdleAction::Suspend
            }
        );
        assert!(matches!(c.egress, Egress::Policy(_)));
        assert_eq!(c.limits.max_time_limit, Duration::from_secs(1800));
        assert_eq!(c.limits.max_sandboxes_per_owner, 10);
        assert!(matches!(c.kernels, Kernels::Set(_)));

        let mut other = key();
        other.template = "minimal".into();
        let o = profiles.config(&other).unwrap();
        assert_ne!(o.save_dir, c.save_dir);
        assert_eq!(o.cache_dir, c.cache_dir);
        assert_eq!(o.prepare, "");

        let mut lost = key();
        lost.kernel_set = "gone".into();
        assert!(matches!(
            profiles.config(&lost),
            Err(ServiceError::Internal(t)) if t.contains("gone")
        ));
        let _ = std::fs::remove_dir_all(&tmp);
    }
}
