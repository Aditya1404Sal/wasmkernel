// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The data disk of the base and of each sandbox.

mod common;

use std::fs;
use std::path::{Path, PathBuf};

use common::{TempDir, config, test_set};
use wasmkernel_sandbox::testing;
use wasmkernel_sandbox::{Cmd, Error, Exit, Limits, OwnerSpec, Sandboxes};

fn sandboxes(dir: &TempDir) -> Option<Sandboxes> {
    let mut c = config(&test_set()?);
    c.save_dir = Some(dir.0.clone());
    c.data_disk_mib = Some(1024);
    Some(Sandboxes::new(c).unwrap())
}

#[test]
fn base_with_a_data_disk_puts_root_changes_on_it() {
    let dir = TempDir::new();
    let Some(sbs) = sandboxes(&dir) else { return };
    let sb = sbs.open("a").unwrap();
    let out = sb.run("kw-overlay status", Limits::default()).unwrap();
    assert_eq!(out.exit, Exit::Status(0), "{out:?}");
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(text.contains("changes in /data/distros/"), "{text}");
    // The base's disk and the sandbox's own clone, each with its sidecar.
    for (folder, files) in [("base", 1), ("live", 1)] {
        let mut disks = Vec::new();
        let mut stack = vec![dir.0.join("v1").join(folder)];
        while let Some(d) = stack.pop() {
            for e in std::fs::read_dir(d).unwrap().flatten() {
                match e.path().is_dir() {
                    true => stack.push(e.path()),
                    false => disks.push(e.file_name().to_string_lossy().into_owned()),
                }
            }
        }
        let n = |suffix: &str| disks.iter().filter(|f| f.ends_with(suffix)).count();
        assert_eq!(
            (n(".kwdisk"), n(".kwdisk.kwsnap")),
            (files, files),
            "{folder}: {disks:?}"
        );
    }
}

#[test]
fn a_write_past_the_disk_size_fails() {
    let dir = TempDir::new();
    let Some(sbs) = sandboxes(&dir) else { return };
    let sb = sbs.open("a").unwrap();
    // 900 MiB do not fit the 512 MiB memory-backed root, so this proves the root is on the disk.
    let fill = Cmd::new("dd if=/dev/zero of=/root/big bs=1M count=900 && sync").root();
    let out = sb.run(fill, Limits::default()).unwrap();
    assert_eq!(out.exit, Exit::Status(0), "{out:?}");
    // The 1024 MiB disk has about 980 MiB free: 200 MiB more do not fit.
    let more = Cmd::new("dd if=/dev/zero of=/root/big2 bs=1M count=200").root();
    let out = sb.run(more, Limits::default()).unwrap();
    assert_ne!(out.exit, Exit::Status(0), "{out:?}");
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(err.contains("No space left on device"), "{err}");
}

#[test]
fn a_reopened_name_gets_its_own_disk_path() {
    let dir = TempDir::new();
    let Some(sbs) = sandboxes(&dir) else { return };
    let live_disks = || -> Vec<String> {
        let mut found = Vec::new();
        let Ok(owners) = std::fs::read_dir(dir.0.join("v1").join("live")) else {
            return found;
        };
        for owner in owners.flatten() {
            for f in std::fs::read_dir(owner.path()).unwrap().flatten() {
                let name = f.file_name().to_string_lossy().into_owned();
                if name.ends_with(".kwdisk") {
                    found.push(name);
                }
            }
        }
        found.sort();
        found
    };
    let first = sbs.open("a").unwrap();
    let before = live_disks();
    first.close().unwrap();
    let _second = sbs.open("a").unwrap();
    let after = live_disks();
    // The first start's disk went with its close; the second runs on a path of its own.
    assert_eq!(before.len(), 1, "{before:?}");
    assert_eq!(after.len(), 1, "{after:?}");
    assert_ne!(after[0], before[0]);
    assert!(after[0].starts_with("a."), "{after:?}");
}

/// The files under `dir` (recursively) whose names end in `suffix`.
fn files(dir: &Path, suffix: &str) -> Vec<PathBuf> {
    let mut found = Vec::new();
    let mut stack = vec![dir.to_path_buf()];
    while let Some(d) = stack.pop() {
        let Ok(entries) = fs::read_dir(d) else {
            continue;
        };
        for e in entries.flatten() {
            match e.path().is_dir() {
                true => stack.push(e.path()),
                false if e.file_name().to_string_lossy().ends_with(suffix) => found.push(e.path()),
                false => {}
            }
        }
    }
    found.sort();
    found
}

fn live_disks(dir: &TempDir) -> Vec<PathBuf> {
    files(&dir.0.join("v1").join("live"), ".kwdisk")
}

fn sidecar(disk: &Path) -> PathBuf {
    PathBuf::from(format!("{}.kwsnap", disk.display()))
}

fn ok(sb: &wasmkernel_sandbox::Sandbox, cmd: impl Into<Cmd>) {
    let out = sb.run(cmd, Limits::default()).unwrap();
    assert_eq!(out.exit, Exit::Status(0), "{out:?}");
}

#[test]
fn two_sandboxes_have_separate_disks() {
    let dir = TempDir::new();
    let Some(sbs) = sandboxes(&dir) else { return };
    let (a, b) = (sbs.open("a").unwrap(), sbs.open("b").unwrap());
    ok(&a, Cmd::new("echo hi > /root/x && sync").root());
    let out = b
        .run(Cmd::new("test -e /root/x").root(), Limits::default())
        .unwrap();
    assert_eq!(out.exit, Exit::Status(1), "{out:?}");
    assert_eq!(live_disks(&dir).len(), 2);
}

#[test]
fn a_new_sandbox_disk_takes_no_space_until_written() {
    let dir = TempDir::new();
    let Some(sbs) = sandboxes(&dir) else { return };
    let sb = sbs.open("a").unwrap();
    let base = files(&dir.0.join("v1").join("base"), ".kwdisk");
    let live = live_disks(&dir);
    assert_eq!((base.len(), live.len()), (1, 1), "{base:?} {live:?}");
    let before = testing::allocated_bytes(&live[0]).unwrap();
    let source = testing::allocated_bytes(&base[0]).unwrap();
    assert!(before < source + (1 << 20), "{before} against {source}");
    let write = Cmd::new("dd if=/dev/urandom of=/root/big bs=1M count=64 && sync").root();
    ok(&sb, write);
    let after = testing::allocated_bytes(&live[0]).unwrap();
    assert!(after >= before + (64 << 20), "{before} -> {after}");
}

#[test]
fn closing_a_sandbox_removes_its_live_disk() {
    let dir = TempDir::new();
    let Some(sbs) = sandboxes(&dir) else { return };
    let sb = sbs.open("a").unwrap();
    let live = live_disks(&dir);
    assert_eq!(live.len(), 1);
    assert!(sidecar(&live[0]).is_file());
    sb.close().unwrap();
    assert!(!live[0].exists() && !sidecar(&live[0]).exists());
}

#[test]
fn an_ended_sandbox_removes_its_live_disk() {
    let dir = TempDir::new();
    let Some(sbs) = sandboxes(&dir) else { return };
    let sb = sbs.open("a").unwrap();
    let live = live_disks(&dir);
    assert_eq!(live.len(), 1);
    // Powering off ends the machine; the next call records the end.
    let _ = sb.run(Cmd::new("poweroff -f").root(), Limits::default());
    let _ = sb.state();
    assert!(!live[0].exists() && !sidecar(&live[0]).exists());
}

fn okey(save_key: &str) -> String {
    use sha2::{Digest, Sha256};
    let hex: String = Sha256::digest(save_key.as_bytes())
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
    hex[..32].to_string()
}

#[test]
fn delete_saved_removes_the_saved_disk() {
    let dir = TempDir::new();
    let Some(sbs) = sandboxes(&dir) else { return };
    let sb = sbs.open("a").unwrap();
    sb.save().unwrap();
    sb.close().unwrap();
    // A save writes no disk yet: place one where a save will put it.
    let saved = testing::saved_disk(&dir.0, "default", "a");
    assert_eq!(
        saved.parent().unwrap(),
        dir.0.join("v1").join("w").join(okey("default"))
    );
    fs::write(&saved, b"disk").unwrap();
    fs::write(sidecar(&saved), b"{}").unwrap();
    sbs.delete_saved("a").unwrap();
    assert!(!saved.exists() && !sidecar(&saved).exists());
    assert!(files(&dir.0.join("v1").join("w"), ".kwsnap.zst").is_empty());
}

#[test]
fn restoring_without_the_saved_disk_fails() {
    let dir = TempDir::new();
    let Some(sbs) = sandboxes(&dir) else { return };
    let sb = sbs.open("a").unwrap();
    sb.save().unwrap();
    sb.close().unwrap();
    let e = sbs.open("a").map(drop).unwrap_err();
    assert!(
        matches!(&e, Error::RestoreFailed(t) if t.contains("saved disk")),
        "{e}"
    );
    assert!(
        live_disks(&dir).is_empty(),
        "a failed start leaves no clone"
    );
    // Its saved state is still there.
    assert_eq!(files(&dir.0.join("v1").join("w"), ".kwsnap.zst").len(), 1);
}

#[test]
fn a_new_sandboxes_removes_live_disks_a_dead_process_left() {
    let dir = TempDir::new();
    let v1 = dir.0.join("v1");
    for d in ["live/x", "base", "w/x"] {
        fs::create_dir_all(v1.join(d)).unwrap();
        fs::write(v1.join(d).join("f.kwdisk"), b"disk").unwrap();
    }
    let Some(_sbs) = sandboxes(&dir) else { return };
    assert!(!v1.join("live").join("x").exists());
    assert!(v1.join("base").join("f.kwdisk").is_file());
    assert!(v1.join("w").join("x").join("f.kwdisk").is_file());
}

#[test]
fn snapshot_is_not_supported_with_a_data_disk() {
    let Some(set) = test_set() else { return };
    // A snapshot from a sandbox without a data disk, in a folder of its own.
    let plain_dir = TempDir::new();
    let mut c = config(&set);
    c.save_dir = Some(plain_dir.0.clone());
    let plain = Sandboxes::new(c).unwrap();
    let snap = plain.open("p").unwrap().snapshot().unwrap();

    let dir = TempDir::new();
    let Some(sbs) = sandboxes(&dir) else { return };
    let sb = sbs.open("a").unwrap();
    let e = sb.snapshot().map(drop).unwrap_err();
    assert!(matches!(e, Error::NotSupported(_)), "{e}");
    let owner = sbs
        .owner(OwnerSpec {
            save_key: "o".into(),
            ..OwnerSpec::default()
        })
        .unwrap();
    let e = owner.open_from("b", snap).map(drop).unwrap_err();
    assert!(matches!(e, Error::NotSupported(_)), "{e}");
}

#[test]
fn a_base_build_leaves_no_template_file() {
    let dir = TempDir::new();
    let Some(sbs) = sandboxes(&dir) else { return };
    sbs.prepare().unwrap();
    let base = dir.0.join("v1").join("base");
    assert!(
        files(&base, ".kwsparse").is_empty(),
        "{:?}",
        files(&base, "")
    );
    assert_eq!(files(&base, ".kwdisk").len(), 1);
}

#[test]
fn a_later_sandboxes_reuses_the_base_and_its_disk() {
    let dir = TempDir::new();
    let base = dir.0.join("v1").join("base");
    let stamps = || -> Vec<(PathBuf, std::time::SystemTime)> {
        files(&base, "")
            .into_iter()
            .map(|f| {
                let t = fs::metadata(&f).unwrap().modified().unwrap();
                (f, t)
            })
            .collect()
    };
    let before = {
        let Some(first) = sandboxes(&dir) else { return };
        first.open("a").unwrap();
        assert_eq!(first.stats().bases_built, 1);
        first.shutdown();
        stamps()
    };
    assert!(!before.is_empty());
    let second = sandboxes(&dir).unwrap();
    let b = second.open("b").unwrap();
    ok(&b, "true");
    assert_eq!(second.stats().bases_built, 0);
    assert_eq!(stamps(), before);
}

#[test]
fn a_missing_base_disk_rebuilds_the_base() {
    let dir = TempDir::new();
    {
        let Some(first) = sandboxes(&dir) else { return };
        first.open("a").unwrap();
        first.shutdown();
    }
    for disk in files(&dir.0.join("v1").join("base"), ".kwdisk") {
        fs::remove_file(sidecar(&disk)).unwrap();
        fs::remove_file(disk).unwrap();
    }
    let second = sandboxes(&dir).unwrap();
    let b = second.open("b").unwrap();
    ok(&b, "true");
    assert_eq!(second.stats().bases_built, 1);
    assert_eq!(files(&dir.0.join("v1").join("base"), ".kwdisk").len(), 1);
}

#[test]
fn a_disk_above_the_template_is_grown() {
    let Some(set) = test_set() else { return };
    let dir = TempDir::new();
    let mut c = config(&set);
    c.save_dir = Some(dir.0.clone());
    c.data_disk_mib = Some(4096);
    let sbs = Sandboxes::new(c).unwrap();
    let sb = sbs.open("a").unwrap();
    let out = sb
        .run("df -m /data | tail -n 1", Limits::default())
        .unwrap();
    assert_eq!(out.exit, Exit::Status(0), "{out:?}");
    let text = String::from_utf8_lossy(&out.stdout).into_owned();
    let size: u64 = text
        .split_whitespace()
        .nth(1)
        .and_then(|s| s.parse().ok())
        .unwrap_or(0);
    assert!(size > 4000, "{text}");
}
