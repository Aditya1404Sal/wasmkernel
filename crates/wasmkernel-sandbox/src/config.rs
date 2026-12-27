// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The config and its checks, and the kernel set it resolves to.

use std::path::PathBuf;
use std::time::Duration;

use wasmkernel::{CpuEngine, Download, KernelSet};

use crate::egress::Egress;
use crate::error::Error;

/// Where the kernel and the image come from.
#[derive(Clone, Default)]
pub enum Kernels {
    /// Not chosen: `Sandboxes::new` refuses.
    #[default]
    Unset,
    Set(KernelSet),
    Download(Download),
}

/// What one `Sandboxes` runs with.
#[derive(Clone)]
pub struct Config {
    pub kernels: Kernels,
    /// 1 to 16.
    pub cpus: u32,
    /// 256 to 4096.
    pub memory_mib: u64,
    /// Run once as root in the base, exactly as given.
    pub prepare: String,
    /// Above zero, at most 365 days.
    pub prepare_time_limit: Duration,
    /// None: no save, idle stops, the base is built in each process.
    pub save_dir: Option<PathBuf>,
    /// Where the base's files are, `<base_dir>/v1/base/<key>.*`, so that processes can share
    /// them. None: `save_dir`. A base built here that cannot be written there is an error.
    pub base_dir: Option<PathBuf>,
    /// Build the base when its folder has none. False: `open` and `prepare` answer
    /// `Error::NoBase`, and nothing is written into `base_dir`, which may be read only.
    pub build_base: bool,
    /// None: `wasmkernel::default_cache_dir()` (compiled kernel, downloaded sets).
    pub cache_dir: Option<PathBuf>,
    pub egress: Egress,
    pub limits: HostLimits,
    pub idle: Idle,
    /// Linux only.
    pub maps: MapShare,
    /// The shell state's folder in the guest: absolute, of `[A-Za-z0-9/._-]`.
    pub guest_state_dir: String,
    /// The first word of the library's log lines.
    pub log_prefix: String,
    /// What runs the guests' user code; not in the base's key. One VM serves a process: `Auto` falls back to
    /// kwemu while another sandbox holds it, and `Native` fails to open.
    pub cpu_engine: CpuEngine,
    /// Some: every sandbox runs on a sparse ext4 data disk of this many MiB (1024 to 32768), a
    /// copy-on-write clone of the base's, and its root changes go to `/data`. A fork's child gets
    /// a clone of its parent's, and a save or an idle suspend keeps one beside the saved state.
    /// Needs `save_dir`.
    pub data_disk_mib: Option<u32>,
}

impl Default for Config {
    fn default() -> Config {
        Config {
            kernels: Kernels::Unset,
            cpus: 2,
            memory_mib: 512,
            prepare: String::new(),
            prepare_time_limit: Duration::from_secs(600),
            save_dir: None,
            base_dir: None,
            build_base: true,
            cache_dir: None,
            egress: Egress::None,
            limits: HostLimits::default(),
            idle: Idle::default(),
            maps: MapShare::Auto,
            guest_state_dir: "/run/wasmkernel-sandbox".into(),
            log_prefix: "wasmkernel-sandbox".into(),
            cpu_engine: CpuEngine::Kwemu,
            data_disk_mib: None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HostLimits {
    /// Lowered by the map cap on Linux.
    pub max_sandboxes: usize,
    pub max_sandboxes_per_owner: usize,
    pub max_saved_per_owner: usize,
    pub max_running_per_sandbox: usize,
    /// Each time limit is above zero and at most 365 days.
    pub default_time_limit: Duration,
    pub max_time_limit: Duration,
    /// Per stream.
    pub max_output_bytes: usize,
    /// Files and stdin.
    pub max_file_bytes: usize,
    pub jit_budget: u32,
    /// The guest's live tasks; at least 128 + 16 per CPU.
    pub max_tasks: u32,
    pub net_max_connections: usize,
    /// Starts, restores, saves, forks and suspends at once.
    pub concurrent_starts: usize,
}

impl Default for HostLimits {
    fn default() -> HostLimits {
        HostLimits {
            max_sandboxes: 16,
            max_sandboxes_per_owner: 4,
            max_saved_per_owner: 8,
            max_running_per_sandbox: 4,
            default_time_limit: Duration::from_secs(60),
            max_time_limit: Duration::from_secs(600),
            max_output_bytes: 1 << 20,
            max_file_bytes: 16 << 20,
            jit_budget: 2048,
            max_tasks: 512,
            net_max_connections: 64,
            concurrent_starts: 4,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Idle {
    /// None: never idle.
    pub timeout: Option<Duration>,
    pub action: IdleAction,
}

impl Default for Idle {
    fn default() -> Idle {
        Idle {
            timeout: Some(Duration::from_secs(1800)),
            action: IdleAction::Suspend,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum IdleAction {
    Suspend,
    Stop,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum MapShare {
    #[default]
    Auto,
    Reserve(u64),
    Off,
}

/// What `Sandboxes::stats` counts.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Stats {
    /// Sandboxes that hold a machine; it can trail `list()` for a moment after a stop or a suspend.
    pub live: usize,
    pub bases_built: usize,
    pub max_sandboxes: usize,
}

/// The longest duration a config takes: a deadline from now never overflows.
const MAX_DURATION: Duration = Duration::from_secs(365 * 86_400);

fn bad(field: &str, why: &str) -> Error {
    Error::Config(format!("{field}: {why}"))
}

impl Config {
    /// An error names the field.
    pub(crate) fn check(&self) -> Result<(), Error> {
        let l = &self.limits;
        if !(1..=16).contains(&self.cpus) {
            return Err(bad("cpus", "must be 1 to 16"));
        }
        if !(256..=4096).contains(&self.memory_mib) {
            return Err(bad("memory_mib", "must be 256 to 4096"));
        }
        let counts = [
            ("max_sandboxes", l.max_sandboxes),
            ("max_sandboxes_per_owner", l.max_sandboxes_per_owner),
            ("max_saved_per_owner", l.max_saved_per_owner),
            ("max_running_per_sandbox", l.max_running_per_sandbox),
            ("max_output_bytes", l.max_output_bytes),
            ("max_file_bytes", l.max_file_bytes),
            ("jit_budget", l.jit_budget as usize),
            ("net_max_connections", l.net_max_connections),
            ("concurrent_starts", l.concurrent_starts),
        ];
        if let Some((field, _)) = counts.iter().find(|(_, n)| *n < 1) {
            return Err(bad(field, "must be at least 1"));
        }
        // An idle guest has about 59 + 6.5 x (cpus - 4) tasks; `threads-max` is 32 below this.
        let floor = 128 + 16 * self.cpus;
        if l.max_tasks < floor {
            let why = format!(
                "must be at least {floor} at {} CPUs (128 + 16 per CPU)",
                self.cpus
            );
            return Err(bad("max_tasks", &why));
        }
        let durations = [
            ("default_time_limit", l.default_time_limit),
            ("max_time_limit", l.max_time_limit),
            ("prepare_time_limit", self.prepare_time_limit),
        ];
        if let Some((field, _)) = durations
            .iter()
            .find(|(_, d)| d.is_zero() || *d > MAX_DURATION)
        {
            return Err(bad(field, "must be above zero and at most 365 days"));
        }
        if l.default_time_limit > l.max_time_limit {
            return Err(bad("default_time_limit", "must not exceed max_time_limit"));
        }
        if self.idle.timeout == Some(Duration::ZERO) {
            return Err(bad("idle.timeout", "must not be zero"));
        }
        let dir = &self.guest_state_dir;
        let safe = |b: u8| b.is_ascii_alphanumeric() || matches!(b, b'/' | b'.' | b'_' | b'-');
        if !dir.starts_with('/') || !dir.bytes().all(safe) {
            return Err(bad(
                "guest_state_dir",
                "must be absolute, of [A-Za-z0-9/._-]",
            ));
        }
        if let Some(mib) = self.data_disk_mib {
            if !(1024..=32768).contains(&mib) {
                return Err(bad("data_disk_mib", "must be 1024 to 32768"));
            }
            if self.save_dir.is_none() {
                return Err(bad("data_disk_mib", "needs save_dir"));
            }
        }
        Ok(())
    }
}

/// The kernel set to run: checked, or fetched into the config's cache.
pub(crate) fn resolve(cfg: &Config) -> Result<KernelSet, Error> {
    match &cfg.kernels {
        Kernels::Unset => Err(Error::Config(
            "no kernel set: give Kernels::Set(KernelSet::from_dir(..)) or Kernels::Download(Download::pinned())"
                .into(),
        )),
        Kernels::Set(set) => {
            set.verify()?;
            Ok(set.clone())
        }
        Kernels::Download(d) => {
            let prefix = cfg.log_prefix.clone();
            let mut d = d.clone().log(move |line| tracing::info!("{prefix}: {line}"));
            if let Some(dir) = &cfg.cache_dir {
                d = d.cache_dir(dir);
            }
            Ok(d.fetch()?)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Sandboxes;

    #[test]
    fn defaults_are_the_specs() {
        let c = Config::default();
        assert!(matches!(c.kernels, Kernels::Unset));
        assert_eq!((c.cpus, c.memory_mib), (2, 512));
        assert_eq!(c.prepare, "");
        assert_eq!(c.prepare_time_limit, Duration::from_secs(600));
        assert!(c.save_dir.is_none() && c.cache_dir.is_none());
        assert!(c.base_dir.is_none() && c.build_base);
        assert!(matches!(c.egress, Egress::None));
        let l = c.limits;
        assert_eq!(
            (
                l.max_sandboxes,
                l.max_sandboxes_per_owner,
                l.max_saved_per_owner,
                l.max_running_per_sandbox
            ),
            (16, 4, 8, 4)
        );
        assert_eq!(l.default_time_limit, Duration::from_secs(60));
        assert_eq!(l.max_time_limit, Duration::from_secs(600));
        assert_eq!((l.max_output_bytes, l.max_file_bytes), (1 << 20, 16 << 20));
        assert_eq!(
            (
                l.jit_budget,
                l.max_tasks,
                l.net_max_connections,
                l.concurrent_starts
            ),
            (2048, 512, 64, 4)
        );
        assert_eq!(c.idle.timeout, Some(Duration::from_secs(1800)));
        assert_eq!(c.idle.action, IdleAction::Suspend);
        assert_eq!(c.maps, MapShare::Auto);
        assert_eq!(c.guest_state_dir, "/run/wasmkernel-sandbox");
        assert_eq!(c.log_prefix, "wasmkernel-sandbox");
        assert_eq!(c.data_disk_mib, None);
    }

    #[test]
    fn data_disk_needs_save_dir() {
        let mut c = Config {
            data_disk_mib: Some(1024),
            ..Config::default()
        };
        let Err(Error::Config(t)) = c.check() else {
            panic!("accepted")
        };
        assert_eq!(t, "data_disk_mib: needs save_dir");
        c.save_dir = Some("/s".into());
        assert!(c.check().is_ok());
    }

    #[test]
    fn data_disk_must_be_1024_to_32768() {
        let mut c = Config {
            save_dir: Some("/s".into()),
            ..Config::default()
        };
        for mib in [1023, 32769] {
            c.data_disk_mib = Some(mib);
            let Err(Error::Config(t)) = c.check() else {
                panic!("{mib} accepted")
            };
            assert_eq!(t, "data_disk_mib: must be 1024 to 32768");
        }
        for mib in [1024, 32768] {
            c.data_disk_mib = Some(mib);
            assert!(c.check().is_ok(), "{mib}");
        }
    }

    #[test]
    fn out_of_range_values_name_their_field() {
        type Edit = fn(&mut Config);
        let cases: [(&str, Edit); 17] = [
            ("cpus", |c| c.cpus = 0),
            ("cpus", |c| c.cpus = 17),
            ("memory_mib", |c| c.memory_mib = 255),
            ("memory_mib", |c| c.memory_mib = 4097),
            ("default_time_limit", |c| {
                c.limits.default_time_limit = Duration::from_secs(700);
                c.limits.max_time_limit = Duration::from_secs(600);
            }),
            ("default_time_limit", |c| {
                c.limits.default_time_limit = Duration::ZERO
            }),
            ("max_time_limit", |c| {
                c.limits.max_time_limit = Duration::ZERO
            }),
            ("max_time_limit", |c| {
                c.limits.max_time_limit = Duration::MAX
            }),
            ("prepare_time_limit", |c| {
                c.prepare_time_limit = Duration::ZERO
            }),
            ("prepare_time_limit", |c| {
                c.prepare_time_limit = Duration::MAX
            }),
            ("max_sandboxes", |c| c.limits.max_sandboxes = 0),
            ("max_tasks", |c| c.limits.max_tasks = 100),
            ("max_tasks", |c| {
                c.cpus = 16;
                c.limits.max_tasks = 300;
            }),
            ("guest_state_dir", |c| c.guest_state_dir = "run/x".into()),
            ("guest_state_dir", |c| c.guest_state_dir = "/run/a b".into()),
            ("guest_state_dir", |c| c.guest_state_dir = "/run/$x".into()),
            ("idle", |c| c.idle.timeout = Some(Duration::ZERO)),
        ];
        for (field, edit) in cases {
            let mut c = Config::default();
            edit(&mut c);
            match c.check() {
                Err(Error::Config(t)) => assert!(t.contains(field), "{field}: {t}"),
                other => panic!("{field}: {other:?}"),
            }
        }
        assert!(Config::default().check().is_ok());
        let mut c = Config::default();
        (c.cpus, c.limits.max_tasks) = (16, 384);
        c.prepare_time_limit = Duration::from_secs(365 * 86_400);
        assert!(c.check().is_ok());
    }

    #[test]
    fn the_default_kernels_are_unset() {
        let e = Sandboxes::new(Config::default()).unwrap_err();
        assert_eq!(
            e,
            Error::Config(
                "no kernel set: give Kernels::Set(KernelSet::from_dir(..)) or Kernels::Download(Download::pinned())"
                    .into()
            )
        );
    }

    #[test]
    fn a_wrong_sha256_fails_new_naming_the_file_and_both_hashes() {
        let dir = std::env::temp_dir().join(format!("wks-test-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let (k, i) = (dir.join("k.wasm"), dir.join("i.erofs"));
        std::fs::write(&k, b"kernel").unwrap();
        std::fs::write(&i, b"image").unwrap();
        let hex = |b: &[u8]| {
            use sha2::{Digest, Sha256};
            Sha256::digest(b)
                .iter()
                .map(|x| format!("{x:02x}"))
                .collect::<String>()
        };
        let wrong = "0".repeat(64);
        let set = KernelSet::new(&k, &hex(b"kernel"), &i, &wrong).unwrap();
        let c = Config {
            kernels: Kernels::Set(set),
            ..Config::default()
        };
        let Err(Error::Kernel(e)) = Sandboxes::new(c) else {
            panic!("not a kernel error")
        };
        let text = e.to_string();
        assert!(
            text.contains(i.to_str().unwrap())
                && text.contains(&wrong)
                && text.contains(&hex(b"image")),
            "{text}"
        );
        let _ = std::fs::remove_dir_all(&dir);
    }
}
