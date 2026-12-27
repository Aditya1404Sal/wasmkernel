// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Confinement on Linux, as root: `sh deploy/linux-test.sh cargo test -p wasmkernel-server --test
//! confine -- --ignored`, or CI's root step. Each test starts `wasmkernel-server worker --probe`
//! (or `builder --probe`) as uid 0, which drops to its `--uid` and confines itself as a worker
//! (or a builder) does, then tries one thing; or a supervisor that must refuse to start. Without
//! root each test fails.
#![cfg(target_os = "linux")]

mod pod;

use std::fs;
use std::net::TcpListener;
use std::os::unix::fs::{DirBuilderExt, MetadataExt, PermissionsExt};
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::thread;
use std::time::{Duration, Instant};

use wasmkernel_server::bases;
use wasmkernel_server::config::{Mode, ServerConfig};

use pod::{TempDir, empty_set, euid, quoted, write_secret};

const EXE: &str = env!("CARGO_BIN_EXE_wasmkernel-server");
/// Two accounts' uids and one no account has.
const A: u32 = 10_000;
const B: u32 = 10_001;
/// The builders' uid, `first_uid - 1`.
const BUILDER: u32 = 9_999;

/// A pod's state as its supervisor leaves it, a kernel set and a config with `confine = true`.
struct Pod {
    dir: TempDir,
    state: PathBuf,
    config: PathBuf,
}

impl Pod {
    fn new() -> Pod {
        assert_eq!(euid(), 0, "the confinement tests run as root");
        let dir = TempDir::with_mode(0o755);
        let state = dir.0.join("pod");
        for (sub, mode) in [
            ("", 0o755),
            ("workers", 0o1733),
            ("builds", 0o1733),
            ("run", 0o700),
            ("shared", 0o755),
            ("shared/cache", 0o755),
            ("shared/bases", 0o755),
        ] {
            let d = state.join(sub);
            fs::DirBuilder::new().mode(mode).create(&d).unwrap();
            fs::set_permissions(&d, fs::Permissions::from_mode(mode)).unwrap();
        }
        let set = dir.0.join("set");
        empty_set(&set);
        let secret = dir.0.join("secret");
        write_secret(&secret, "s3cret");
        let example = Path::new(env!("CARGO_MANIFEST_DIR")).join("config.example.toml");
        let mut text = fs::read_to_string(example).unwrap();
        text = text.replace("\"/path/to/state\"", &quoted(&state));
        text = text.replace("\"/path/to/kernels/d972500-d7.1\"", &quoted(&set));
        text.push_str(&format!(
            "\n[sandboxes]\nlisten = \"127.0.0.1:0\"\ninternal_secret_file = {}\nconfine = true\n\
             warm_profiles = []\n",
            quoted(&secret)
        ));
        let config = dir.0.join("sandboxes.toml");
        fs::write(&config, text).unwrap();
        fs::set_permissions(&config, fs::Permissions::from_mode(0o644)).unwrap();
        Pod { dir, state, config }
    }

    /// The probe `what` as a worker of `uid`: its one line.
    fn probe(&self, uid: u32, what: &[&str]) -> String {
        self.probed("worker", uid, what, &[])
    }

    /// The probe `what` as a builder of `uid` that builds in `out`: its one line.
    fn build_probe(&self, uid: u32, out: &Path, what: &[&str]) -> String {
        self.probed("builder", uid, what, &["--out", &text(out)])
    }

    fn probed(&self, mode: &str, uid: u32, what: &[&str], extra: &[&str]) -> String {
        let out = Command::new(EXE)
            .args([mode, "--probe"])
            .args(what)
            .args(["--uid", &uid.to_string(), "--config"])
            .arg(&self.config)
            .args(extra)
            .output()
            .unwrap();
        assert!(out.status.success(), "{mode} probe {what:?}: {out:?}");
        String::from_utf8(out.stdout).unwrap().trim().to_string()
    }

    fn own(&self, uid: u32) -> PathBuf {
        self.state.join("workers").join(uid.to_string())
    }

    /// A root file of `mode` with `text` at `path`.
    fn root_file(&self, path: &Path, mode: u32) {
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, b"root's\n").unwrap();
        fs::set_permissions(path, fs::Permissions::from_mode(mode)).unwrap();
    }
}

fn text(path: &Path) -> String {
    path.to_str().unwrap().to_string()
}

/// `chmod MODE PATH` as `uid`, its owner: a pod's uid 0 has no CAP_FOWNER.
fn chmod_as(uid: u32, mode: &str, path: &Path) {
    let mut chmod = Command::new("chmod");
    chmod.arg(mode).arg(path).uid(uid).gid(uid);
    assert!(chmod.status().unwrap().success(), "chmod {mode} {path:?}");
}

/// `cmd` run until it exits, killed after `within`: its output, or None if it did not end.
fn ended_within(mut cmd: Command, within: Duration) -> Option<Output> {
    let mut child = cmd
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let until = Instant::now() + within;
    while Instant::now() < until {
        if child.try_wait().unwrap().is_some() {
            return Some(child.wait_with_output().unwrap());
        }
        thread::sleep(Duration::from_millis(50));
    }
    let _ = child.kill();
    let _ = child.wait();
    None
}

/// The supervisor of `pod` with `env`, as `uid`: its exit code and stderr; it must end.
fn supervisor(pod: &Pod, env: &[(&str, &str)], uid: Option<u32>) -> (Option<i32>, String) {
    let mut cmd = Command::new(EXE);
    cmd.arg("sandboxes").arg("--config").arg(&pod.config);
    cmd.envs(env.iter().copied());
    if let Some(uid) = uid {
        cmd.uid(uid).gid(uid);
    }
    let out = ended_within(cmd, Duration::from_secs(30)).expect("the supervisor did not end");
    (
        out.status.code(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

#[test]
#[ignore = "needs root on Linux: deploy/linux-test.sh or the CI root step"]
fn a_worker_cannot_read_another_workers_folder() {
    let pod = Pod::new();
    let theirs = pod.own(A).join("saved");
    assert_eq!(pod.probe(A, &["write", &text(&theirs)]), "ok");
    assert_eq!(pod.probe(A, &["read", &text(&theirs)]), "ok");
    // Each worker made its own folder, 0700.
    let meta = fs::metadata(pod.own(A)).unwrap();
    assert_eq!((meta.uid(), meta.mode() & 0o7777), (A, 0o700));
    assert_eq!(pod.probe(B, &["read", &text(&theirs)]), "errno 13");
    assert_eq!(pod.probe(B, &["read", &text(&pod.own(A))]), "errno 13");
    // Landlock alone: files that the uid could read are not in the lists.
    let visible = pod.state.join("uids.json");
    pod.root_file(&visible, 0o644);
    assert_eq!(pod.probe(B, &["read", &text(&visible)]), "errno 13");
    assert_eq!(pod.probe(B, &["read", &text(&pod.config)]), "errno 13");
    assert_eq!(pod.probe(B, &["read", &text(&pod.dir.0)]), "errno 13");
    assert_eq!(pod.probe(B, &["read", &text(&pod.own(B))]), "ok");
}

#[test]
#[ignore = "needs root on Linux: deploy/linux-test.sh or the CI root step"]
fn a_worker_cannot_write_a_base_or_the_cache() {
    let pod = Pod::new();
    let base = pod.state.join("shared/bases/v1/base");
    let cache = pod.state.join("shared/cache");
    // Mode 0666: the uid could write them; landlock refuses.
    for (file, mode) in [
        (base.join("k.kwdisk"), 0o644),
        (base.join("open.kwdisk"), 0o666),
        (cache.join("k.cwasm"), 0o644),
        (cache.join("open.cwasm"), 0o666),
    ] {
        pod.root_file(&file, mode);
        assert_eq!(
            pod.probe(A, &["write", &text(&file)]),
            "errno 13",
            "{file:?}"
        );
        assert_eq!(pod.probe(A, &["read", &text(&file)]), "ok", "{file:?}");
        assert_eq!(fs::read(&file).unwrap(), b"root's\n");
    }
    fs::set_permissions(&cache, fs::Permissions::from_mode(0o777)).unwrap();
    let new = cache.join("new.cwasm");
    assert_eq!(pod.probe(A, &["write", &text(&new)]), "errno 13");
    assert!(!new.exists());
}

#[test]
#[ignore = "needs root on Linux: deploy/linux-test.sh or the CI root step"]
fn a_worker_loads_roots_cache() {
    let pod = Pod::new();
    // With no compiled kernel a worker compiles one and cannot store it.
    let first = pod.probe(A, &["cache"]);
    assert!(first.starts_with("failed: "), "{first}");
    let cfg = ServerConfig::load_for(&pod.config, Mode::Sandboxes).unwrap();
    bases::precompile(&cfg, &bases::shared_dir(&cfg.state_dir)).unwrap();
    let files: Vec<_> = fs::read_dir(pod.state.join("shared/cache"))
        .unwrap()
        .map(|e| e.unwrap().metadata().unwrap())
        .collect();
    assert_eq!(files.len(), 1);
    assert_eq!((files[0].uid(), files[0].mode() & 0o777), (0, 0o644));
    assert_eq!(pod.probe(A, &["cache"]), "ok");
}

#[test]
#[ignore = "needs root on Linux: deploy/linux-test.sh or the CI root step"]
fn a_worker_cannot_connect_outside_80_and_443() {
    let pod = Pod::new();
    let _other = TcpListener::bind("127.0.0.1:2222").unwrap();
    assert_eq!(pod.probe(A, &["connect", "127.0.0.1:2222"]), "errno 13");
    let _https = TcpListener::bind("127.0.0.1:443").unwrap();
    assert_eq!(pod.probe(A, &["connect", "127.0.0.1:443"]), "ok");
}

#[test]
#[ignore = "needs root on Linux: deploy/linux-test.sh or the CI root step"]
fn a_worker_cannot_ptrace_or_unshare() {
    let pod = Pod::new();
    assert_eq!(pod.probe(A, &["ptrace"]), "errno 1");
    assert_eq!(pod.probe(A, &["unshare"]), "errno 1");
}

#[test]
#[ignore = "needs root on Linux: deploy/linux-test.sh or the CI root step"]
fn a_worker_cannot_clone_a_new_namespace() {
    let pod = Pod::new();
    // clone with a namespace flag is refused; clone3, whose flags seccomp cannot read, is gone.
    assert_eq!(pod.probe(A, &["clone-newuser"]), "errno 1");
    assert_eq!(pod.probe(A, &["clone3"]), "errno 38");
}

#[test]
#[ignore = "needs root on Linux: deploy/linux-test.sh or the CI root step"]
fn a_worker_makes_only_unix_inet_and_route_sockets() {
    let pod = Pod::new();
    // Netlink's route protocol stays: the C library reads the host's addresses with it.
    let want = [
        ("socket", "unix", "ok"),
        ("socket", "inet", "ok"),
        ("socket", "inet6", "ok"),
        ("socket", "netlink-route", "ok"),
        ("socket", "netlink-diag", "errno 1"),
        ("socket", "vsock", "errno 1"),
        ("socket", "packet", "errno 1"),
        ("socket", "alg", "errno 1"),
        ("socketpair", "unix", "ok"),
        ("socketpair", "alg", "errno 1"),
    ];
    let got: Vec<_> = want
        .iter()
        .map(|(call, kind, _)| (*call, *kind, pod.probe(A, &[call, kind])))
        .collect();
    let want: Vec<_> = want
        .iter()
        .map(|(c, k, w)| (*c, *k, w.to_string()))
        .collect();
    assert_eq!(got, want);
    // A sandbox's network refuses the host's own addresses, which it reads this way.
    let count = pod.probe(A, &["addresses"]);
    let count = count
        .strip_prefix("ok ")
        .and_then(|n| n.parse::<u32>().ok());
    assert!(count.is_some_and(|n| n > 0), "{count:?}");
    let out = pod.state.join("builds").join(BUILDER.to_string()).join("k");
    assert_eq!(
        pod.build_probe(BUILDER, &out, &["socket", "alg"]),
        "errno 1"
    );
}

#[test]
#[ignore = "needs root on Linux: deploy/linux-test.sh or the CI root step"]
fn a_builder_cannot_write_shared_or_read_a_worker() {
    let pod = Pod::new();
    let saved = pod.own(A).join("saved");
    assert_eq!(pod.probe(A, &["write", &text(&saved)]), "ok");
    let out = pod.state.join("builds").join(BUILDER.to_string()).join("k");
    let build = |what: &[&str]| pod.build_probe(BUILDER, &out, what);
    assert_eq!(build(&["read", &text(&saved)]), "errno 13");
    // Landlock alone: a worker's folder and file that the builder's uid could read.
    chmod_as(A, "755", &pod.own(A));
    chmod_as(A, "644", &saved);
    assert_eq!(build(&["read", &text(&pod.own(A))]), "errno 13");
    assert_eq!(build(&["read", &text(&saved)]), "errno 13");
    // shared/ is read only, also where the uid could write.
    let base = pod.state.join("shared/bases/v1/base/k.kwdisk");
    pod.root_file(&base, 0o666);
    assert_eq!(build(&["read", &text(&base)]), "ok");
    assert_eq!(build(&["write", &text(&base)]), "errno 13");
    assert_eq!(fs::read(&base).unwrap(), b"root's\n");
    let bases = pod.state.join("shared/bases");
    fs::set_permissions(&bases, fs::Permissions::from_mode(0o777)).unwrap();
    let new = bases.join("new.kwdisk");
    assert_eq!(build(&["write", &text(&new)]), "errno 13");
    assert!(!new.exists());
    // Its own build folder it writes.
    assert_eq!(build(&["write", &text(&out.join("built"))]), "ok");
}

#[test]
#[ignore = "needs root on Linux: deploy/linux-test.sh or the CI root step"]
fn a_worker_sees_the_map_cap() {
    let pod = Pod::new();
    let count = fs::read_to_string("/proc/sys/vm/max_map_count").unwrap();
    assert_eq!(pod.probe(A, &["maps"]), format!("ok {}", count.trim()));
}

#[test]
#[ignore = "needs root on Linux: deploy/linux-test.sh or the CI root step"]
fn an_old_landlock_abi_refuses_to_start() {
    let pod = Pod::new();
    let (code, err) = supervisor(&pod, &[("WASMKERNEL_TEST_LANDLOCK_ABI", "3")], None);
    assert_eq!(code, Some(2), "{err}");
    assert!(err.contains("landlock ABI 3 is below 4"), "{err}");
}

#[test]
#[ignore = "needs root on Linux: deploy/linux-test.sh or the CI root step"]
fn a_non_root_supervisor_refuses_to_confine() {
    let pod = Pod::new();
    let (code, err) = supervisor(&pod, &[], Some(65_534));
    assert_eq!(code, Some(2), "{err}");
    assert!(
        err.contains("confine = true needs the supervisor to run as uid 0, not 65534"),
        "{err}"
    );
}
