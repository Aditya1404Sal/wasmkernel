// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The workers' optional cgroups. When `/sys/fs/cgroup` is cgroup v2 and the supervisor's own
//! cgroup is delegated to it (its `cgroup.subtree_control` can be written), the supervisor moves
//! itself into `<own>/supervisor/`, so that its own cgroup holds no process and may hand the
//! memory and cpu controllers on, and starts each worker in `<own>/workers/<uid>/` with
//! `memory.max` = the plan's `max_memory_mib` x `max_live` + 512 MiB and `cpu.max` = the plan's
//! `max_cpus` x `max_live` cores. Without one the plan's caps and the pod's limits bound them.

use std::ffi::CStr;
use std::fs;
use std::io;
use std::os::unix::fs::DirBuilderExt;
use std::path::{Path, PathBuf};

/// The room a worker has beside its sandboxes' memory.
const SPARE_MIB: u64 = 512;
/// `cpu.max`'s period, in microseconds.
const PERIOD_US: u64 = 100_000;
const CONTROLLERS: &str = "+memory +cpu";

/// The memory (bytes) and CPU (cores) caps of a worker whose plan allows `max_live` sandboxes of
/// up to `max_memory_mib` and `max_cpus` each.
pub fn limits(max_memory_mib: u64, max_cpus: u32, max_live: u32) -> (u64, u64) {
    let live = u64::from(max_live);
    let mib = max_memory_mib
        .saturating_mul(live)
        .saturating_add(SPARE_MIB);
    (
        mib.saturating_mul(1 << 20),
        u64::from(max_cpus).saturating_mul(live),
    )
}

/// The workers' cgroups, `<own>/workers/`.
#[derive(Debug, Clone)]
pub struct Cgroups {
    workers: PathBuf,
}

impl Cgroups {
    /// The workers' cgroups under this process's own, made ready; why not, when its cgroup is not
    /// delegated.
    pub fn find() -> Result<Cgroups, String> {
        if !cfg!(target_os = "linux") {
            return Err("cgroups are Linux's".into());
        }
        let own = fs::read_to_string("/proc/self/cgroup").map_err(|e| e.to_string())?;
        Cgroups::under(Path::new("/sys/fs/cgroup"), &own, std::process::id())
    }

    /// As `find`, in the cgroup v2 tree at `root`, for the process `pid` whose
    /// `/proc/<pid>/cgroup` is `own`.
    fn under(root: &Path, own: &str, pid: u32) -> Result<Cgroups, String> {
        let path = own
            .lines()
            .find_map(|l| l.strip_prefix("0::"))
            .filter(|_| root.join("cgroup.controllers").is_file())
            .ok_or("not cgroup v2")?;
        let own = root.join(path.trim().trim_start_matches('/'));
        let controllers = fs::read_to_string(own.join("cgroup.controllers"))
            .map_err(|e| format!("{}: {e}", own.display()))?;
        let words: Vec<&str> = controllers.split_whitespace().collect();
        if !(words.contains(&"memory") && words.contains(&"cpu")) {
            return Err(format!(
                "{} has no memory and cpu controllers",
                own.display()
            ));
        }
        let write = |file: PathBuf, text: &str| {
            fs::write(&file, text).map_err(|e| format!("{}: {e}", file.display()))
        };
        let subtree = own.join("cgroup.subtree_control");
        fs::OpenOptions::new()
            .write(true)
            .open(&subtree)
            .map_err(|e| format!("{}: {e}", subtree.display()))?;
        let (me, workers) = (own.join("supervisor"), own.join("workers"));
        for dir in [&me, &workers] {
            made(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        }
        write(me.join("cgroup.procs"), &pid.to_string())?;
        write(subtree, CONTROLLERS)?;
        write(workers.join("cgroup.subtree_control"), CONTROLLERS)?;
        Ok(Cgroups { workers })
    }

    /// The cgroup of `uid`'s worker with `memory` bytes and `cpus` cores, made if missing: its
    /// `cgroup.procs`, which the worker joins before its exec.
    pub fn prepare(&self, uid: u32, memory: u64, cpus: u64) -> io::Result<PathBuf> {
        let dir = self.workers.join(uid.to_string());
        made(&dir)?;
        fs::write(dir.join("memory.max"), memory.to_string())?;
        let quota = cpus.saturating_mul(PERIOD_US);
        fs::write(dir.join("cpu.max"), format!("{quota} {PERIOD_US}"))?;
        Ok(dir.join("cgroup.procs"))
    }
}

/// `dir` made unless it is there.
fn made(dir: &Path) -> io::Result<()> {
    match fs::DirBuilder::new().mode(0o755).create(dir) {
        Err(e) if e.kind() != io::ErrorKind::AlreadyExists => Err(e),
        _ => Ok(()),
    }
}

/// Moves the calling process into the cgroup of `procs`. In a child before its exec:
/// async-signal-safe.
pub fn enter(procs: &CStr) -> io::Result<()> {
    // SAFETY: a NUL-terminated path; the one-byte buffer outlives the write; the fd is closed once.
    unsafe {
        let fd = libc::open(procs.as_ptr(), libc::O_WRONLY | libc::O_CLOEXEC);
        if fd < 0 {
            return Err(io::Error::last_os_error());
        }
        let wrote = libc::write(fd, b"0".as_ptr().cast(), 1);
        let e = io::Error::last_os_error();
        libc::close(fd);
        match wrote {
            1 => Ok(()),
            _ => Err(e),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_worker_gets_its_plans_caps() {
        // dev: 2048 MiB and 4 CPUs, 10 live.
        assert_eq!(limits(2048, 4, 10), ((2048 * 10 + 512) << 20, 40));
        assert_eq!(limits(u64::MAX, 1, 2).0, u64::MAX);
    }

    #[test]
    fn a_delegated_tree_gets_the_workers_cgroups_and_another_is_refused() {
        let root = std::env::temp_dir().join(format!("wks-cgroup-{}", std::process::id()));
        let _ = fs::remove_dir_all(&root);
        let own = root.join("kubepods/pod1");
        fs::create_dir_all(&own).unwrap();
        fs::write(root.join("cgroup.controllers"), "cpu memory").unwrap();
        fs::write(own.join("cgroup.controllers"), "cpuset cpu io memory pids").unwrap();
        fs::write(own.join("cgroup.subtree_control"), "").unwrap();
        let line = "0::/kubepods/pod1\n";
        let cgroups = Cgroups::under(&root, line, 42).unwrap();
        let read = |p: &str| fs::read_to_string(own.join(p)).unwrap();
        assert_eq!(read("supervisor/cgroup.procs"), "42");
        assert_eq!(read("cgroup.subtree_control"), "+memory +cpu");
        assert_eq!(read("workers/cgroup.subtree_control"), "+memory +cpu");
        let procs = cgroups.prepare(10_000, 3 << 30, 8).unwrap();
        assert_eq!(procs, own.join("workers/10000/cgroup.procs"));
        assert_eq!(read("workers/10000/memory.max"), (3u64 << 30).to_string());
        assert_eq!(read("workers/10000/cpu.max"), "800000 100000");
        // Set up again: the same tree.
        Cgroups::under(&root, line, 43).unwrap();
        // cgroup v1, no controllers or no write to subtree_control: none.
        assert_eq!(
            Cgroups::under(&root, "1:name=systemd:/\n", 42).unwrap_err(),
            "not cgroup v2"
        );
        fs::write(own.join("cgroup.controllers"), "cpu pids").unwrap();
        let e = Cgroups::under(&root, line, 42).unwrap_err();
        assert!(e.ends_with("has no memory and cpu controllers"), "{e}");
        fs::remove_dir_all(&root).unwrap();
        fs::create_dir_all(&own).unwrap();
        fs::write(root.join("cgroup.controllers"), "").unwrap();
        fs::write(own.join("cgroup.controllers"), "cpu memory").unwrap();
        let e = Cgroups::under(&root, line, 42).unwrap_err();
        assert!(e.contains("cgroup.subtree_control"), "{e}");
        let _ = fs::remove_dir_all(&root);
    }
}
