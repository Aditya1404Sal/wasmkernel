// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The data disk of the base and of each sandbox.

mod common;

use std::fs;
use std::path::{Path, PathBuf};
use std::time::Duration;

use common::{TempDir, config, eventually, slack, stdout, test_set};
use wasmkernel_sandbox::testing;
use wasmkernel_sandbox::{
    Cmd, Config, Error, Exit, Idle, IdleAction, Limits, Opened, OwnerSpec, Sandbox, Sandboxes,
    State,
};

fn sandboxes(dir: &TempDir) -> Option<Sandboxes> {
    sandboxes_with(dir, |_| {})
}

fn sandboxes_with(dir: &TempDir, edit: impl FnOnce(&mut Config)) -> Option<Sandboxes> {
    let mut c = config(&test_set()?);
    c.save_dir = Some(dir.0.clone());
    c.data_disk_mib = Some(1024);
    edit(&mut c);
    Some(Sandboxes::new(c).unwrap())
}

/// Idle sandboxes are suspended after 2 s.
fn suspending(c: &mut Config) {
    c.idle = Idle {
        timeout: Some(Duration::from_secs(2)),
        action: IdleAction::Suspend,
    };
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

/// The saved disks of every owner.
fn saved_disks(dir: &TempDir) -> Vec<PathBuf> {
    files(&dir.0.join("v1").join("w"), ".kwdisk")
}

fn sidecar(disk: &Path) -> PathBuf {
    PathBuf::from(format!("{}.kwsnap", disk.display()))
}

fn ok(sb: &Sandbox, cmd: impl Into<Cmd>) {
    let out = sb.run(cmd, Limits::default()).unwrap();
    assert_eq!(out.exit, Exit::Status(0), "{out:?}");
}

/// The file at `path` in the guest, read as root.
fn read(sb: &Sandbox, path: &str) -> String {
    stdout(sb, Cmd::new(format!("cat {path}")).root())
}

/// Whether `path` is there in the guest, looked at as root.
fn exists_in(sb: &Sandbox, path: &str) -> bool {
    let out = sb
        .run(
            Cmd::new(format!("test -e {path}")).root(),
            Limits::default(),
        )
        .unwrap();
    match out.exit {
        Exit::Status(0) => true,
        Exit::Status(1) => false,
        _ => panic!("test -e {path}: {out:?}"),
    }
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
    // Powering off ends the machine; a later call or the keeper records the end.
    let _ = sb.run(Cmd::new("poweroff -f").root(), Limits::default());
    let removed = eventually(slack(Duration::from_secs(5)), || {
        let _ = sb.state();
        !live[0].exists() && !sidecar(&live[0]).exists()
    });
    assert!(removed, "{:?} is still there", live[0]);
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
    let saved = testing::saved_disk(&dir.0, "default", "a").expect("a saved disk");
    assert_eq!(
        saved.parent().unwrap(),
        dir.0.join("v1").join("w").join(okey("default"))
    );
    assert!(saved.is_file() && sidecar(&saved).is_file());
    sbs.delete_saved("a").unwrap();
    assert!(!saved.exists() && !sidecar(&saved).exists());
    assert!(files(&dir.0.join("v1").join("w"), ".kwsnap.zst").is_empty());
    assert!(saved_disks(&dir).is_empty());
}

#[test]
fn delete_saved_removes_the_disk_of_a_snapshot_already_gone() {
    let dir = TempDir::new();
    let Some(sbs) = sandboxes(&dir) else { return };
    let sb = sbs.open("a").unwrap();
    sb.save().unwrap();
    sb.close().unwrap();
    let saved = testing::saved_disk(&dir.0, "default", "a").expect("a saved disk");
    for snap in files(&dir.0.join("v1").join("w"), ".kwsnap.zst") {
        fs::remove_file(snap).unwrap();
    }
    assert_eq!(sbs.delete_saved("a"), Err(Error::NoSavedState));
    assert!(!saved.exists() && !sidecar(&saved).exists());
    assert!(saved_disks(&dir).is_empty());
}

#[test]
fn restoring_without_the_saved_disk_fails() {
    let dir = TempDir::new();
    let Some(sbs) = sandboxes(&dir) else { return };
    let sb = sbs.open("a").unwrap();
    sb.save().unwrap();
    sb.close().unwrap();
    let saved = testing::saved_disk(&dir.0, "default", "a").expect("a saved disk");
    fs::remove_file(sidecar(&saved)).unwrap();
    fs::remove_file(&saved).unwrap();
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

#[test]
fn a_fork_sees_files_written_before_it_and_not_after() {
    let dir = TempDir::new();
    let Some(sbs) = sandboxes(&dir) else { return };
    let p = sbs.open("p").unwrap();
    // Not synced: at the point it is in the guest's memory, on its way to the disk.
    ok(&p, Cmd::new("echo before > /root/before").root());
    let c = p.fork("c").unwrap();
    ok(&p, Cmd::new("echo after > /root/after && sync").root());
    ok(&c, Cmd::new("echo child > /root/child && sync").root());
    assert!(exists_in(&c, "/root/before"));
    assert!(!exists_in(&c, "/root/after"));
    assert!(exists_in(&p, "/root/after"));
    assert!(!exists_in(&p, "/root/child"));
    // With the caches dropped, the child reads its files from its own disk.
    ok(
        &c,
        Cmd::new("sync && echo 3 > /proc/sys/vm/drop_caches").root(),
    );
    assert_eq!(read(&c, "/root/before"), "before\n");
    assert!(!exists_in(&c, "/root/after"));
    assert_eq!(live_disks(&dir).len(), 2);
}

#[test]
fn a_fork_whose_disk_copy_fails_leaves_no_child() {
    let dir = TempDir::new();
    let Some(sbs) = sandboxes(&dir) else { return };
    let p = sbs.open("p").unwrap();
    ok(&p, "true");
    testing::FAIL_DISK_CLONE.arm(&dir.0);
    let e = p.fork("c").map(drop).unwrap_err();
    assert!(matches!(&e, Error::Other(t) if t.contains("disk")), "{e}");
    assert_eq!(live_disks(&dir).len(), 1, "{:?}", live_disks(&dir));
    assert!(sbs.list().unwrap().iter().all(|i| i.name != "c"));
    // The parent runs on, and the name is free.
    ok(&p, "true");
    let c = p.fork("c").unwrap();
    ok(&c, "true");
    assert_eq!(live_disks(&dir).len(), 2);
}

#[test]
fn a_saved_sandbox_restores_its_disk_in_a_new_sandboxes() {
    let dir = TempDir::new();
    {
        let Some(sbs) = sandboxes(&dir) else { return };
        let a = sbs.open("a").unwrap();
        ok(&a, Cmd::new("echo kept > /root/kept").root());
        a.save().unwrap();
        sbs.shutdown();
    }
    let sbs = sandboxes(&dir).unwrap();
    let a = sbs.open("a").unwrap();
    assert_eq!(a.opened(), Some(Opened::Restored));
    assert_eq!(read(&a, "/root/kept"), "kept\n");
    // It runs on a copy: the saved disk stays for the next restore.
    assert_eq!(saved_disks(&dir).len(), 1);
    assert_eq!(live_disks(&dir).len(), 1);
}

#[test]
fn a_second_save_replaces_the_saved_disk() {
    let dir = TempDir::new();
    let Some(sbs) = sandboxes(&dir) else { return };
    let a = sbs.open("a").unwrap();
    a.save().unwrap();
    let first = saved_disks(&dir);
    assert_eq!(first.len(), 1);
    ok(&a, Cmd::new("echo second > /root/f").root());
    a.save().unwrap();
    let second = saved_disks(&dir);
    assert_eq!(second.len(), 1, "{second:?}");
    assert_ne!(second, first);
    assert!(!sidecar(&first[0]).exists());
    a.close().unwrap();
    let a = sbs.open("a").unwrap();
    assert_eq!(read(&a, "/root/f"), "second\n");
}

#[test]
fn a_suspended_sandbox_wakes_with_its_disk() {
    let dir = TempDir::new();
    let Some(sbs) = sandboxes_with(&dir, suspending) else {
        return;
    };
    let a = sbs.open("a").unwrap();
    ok(&a, Cmd::new("echo awake > /root/awake").root());
    let limit = slack(Duration::from_secs(10));
    assert!(
        eventually(limit, || a.state() == Ok(State::Suspended)),
        "not suspended within {limit:?}"
    );
    // Its live disk became its saved disk.
    assert!(live_disks(&dir).is_empty(), "{:?}", live_disks(&dir));
    assert_eq!(saved_disks(&dir).len(), 1);
    assert_eq!(read(&a, "/root/awake"), "awake\n");
    assert_eq!(saved_disks(&dir).len(), 1);
    assert_eq!(live_disks(&dir).len(), 1);
}

#[test]
fn a_fork_of_a_suspended_sandbox_copies_its_saved_disk() {
    let dir = TempDir::new();
    let Some(sbs) = sandboxes_with(&dir, suspending) else {
        return;
    };
    let p = sbs.open("p").unwrap();
    ok(&p, Cmd::new("echo asleep > /root/f").root());
    let limit = slack(Duration::from_secs(10));
    assert!(
        eventually(limit, || p.state() == Ok(State::Suspended)),
        "not suspended within {limit:?}"
    );
    let c = p.fork("c").unwrap();
    assert_eq!(read(&c, "/root/f"), "asleep\n");
    assert_eq!(p.state(), Ok(State::Suspended));
    assert_eq!(saved_disks(&dir).len(), 1);
}

#[test]
fn a_failed_save_keeps_the_old_saved_disk() {
    let dir = TempDir::new();
    {
        let Some(sbs) = sandboxes(&dir) else { return };
        let a = sbs.open("a").unwrap();
        ok(&a, Cmd::new("echo v1 > /root/f").root());
        a.save().unwrap();
        let kept = saved_disks(&dir);
        assert_eq!(kept.len(), 1);
        testing::FAIL_DISK_CLONE.arm(&dir.0);
        ok(&a, Cmd::new("echo v2 > /root/f").root());
        let e = a.save().unwrap_err();
        assert!(matches!(&e, Error::Other(t) if t.contains("disk")), "{e}");
        // Nothing of the failed save is left, and the sandbox runs on.
        assert_eq!(saved_disks(&dir), kept);
        assert_eq!(read(&a, "/root/f"), "v2\n");
        sbs.shutdown();
    }
    let sbs = sandboxes(&dir).unwrap();
    let a = sbs.open("a").unwrap();
    assert_eq!(a.opened(), Some(Opened::Restored));
    assert_eq!(read(&a, "/root/f"), "v1\n");
}

#[test]
fn a_failed_start_removes_its_live_disk() {
    let dir = TempDir::new();
    let Some(sbs) = sandboxes(&dir) else { return };
    let a = sbs.open("a").unwrap();
    a.save().unwrap();
    a.close().unwrap();
    // Not the disk the snapshot recorded: the start copies it, and the boot refuses it.
    let saved = testing::saved_disk(&dir.0, "default", "a").expect("a saved disk");
    fs::write(&saved, b"disk").unwrap();
    fs::write(sidecar(&saved), b"{}").unwrap();
    let e = sbs.open("a").map(drop).unwrap_err();
    assert!(matches!(e, Error::RestoreFailed(_)), "{e}");
    assert!(live_disks(&dir).is_empty(), "{:?}", live_disks(&dir));
}

#[test]
fn a_failed_base_build_leaves_no_base_disk() {
    let dir = TempDir::new();
    let Some(sbs) = sandboxes_with(&dir, |c| c.prepare = "exit 3".into()) else {
        return;
    };
    let e = sbs.open("a").map(drop).unwrap_err();
    assert!(matches!(e, Error::Other(_)), "{e}");
    let base = dir.0.join("v1").join("base");
    for suffix in [".kwdisk", ".kwdisk.kwsnap", ".kwsparse"] {
        assert!(files(&base, suffix).is_empty(), "{:?}", files(&base, ""));
    }
    assert!(live_disks(&dir).is_empty(), "{:?}", live_disks(&dir));
}

#[test]
fn a_failed_commit_write_keeps_the_old_pair() {
    let dir = TempDir::new();
    {
        let Some(sbs) = sandboxes(&dir) else { return };
        let a = sbs.open("a").unwrap();
        ok(&a, Cmd::new("echo v1 > /root/f").root());
        a.save().unwrap();
        let kept = saved_disks(&dir);
        assert_eq!(kept.len(), 1);
        testing::FAIL_BEFORE_COMMIT.arm(&dir.0);
        ok(&a, Cmd::new("echo v2 > /root/f").root());
        let e = a.save().unwrap_err();
        assert!(
            !testing::FAIL_BEFORE_COMMIT.armed(&dir.0),
            "the hook did not fire"
        );
        assert!(
            matches!(&e, Error::Other(t) if t.contains("before its rename")),
            "{e}"
        );
        // The new disk is gone, and the old snapshot still pairs with the old disk.
        assert_eq!(saved_disks(&dir), kept);
        let paired = testing::saved_disk(&dir.0, "default", "a");
        assert_eq!(paired.as_ref(), Some(&kept[0]));
        sbs.shutdown();
    }
    let sbs = sandboxes(&dir).unwrap();
    let a = sbs.open("a").unwrap();
    assert_eq!(a.opened(), Some(Opened::Restored));
    assert_eq!(read(&a, "/root/f"), "v1\n");
}

#[test]
fn an_error_after_the_commit_keeps_the_new_pair() {
    let dir = TempDir::new();
    {
        let Some(sbs) = sandboxes(&dir) else { return };
        let a = sbs.open("a").unwrap();
        ok(&a, Cmd::new("echo v1 > /root/f").root());
        a.save().unwrap();
        let old = saved_disks(&dir);
        testing::FAIL_AFTER_COMMIT.arm(&dir.0);
        ok(&a, Cmd::new("echo v2 > /root/f").root());
        // The rename committed the save: the later error is a warning, and the save answers.
        a.save().unwrap();
        assert!(
            !testing::FAIL_AFTER_COMMIT.armed(&dir.0),
            "the hook did not fire"
        );
        let new = saved_disks(&dir);
        assert_eq!(new.len(), 1, "{new:?}");
        assert_ne!(new, old);
        assert!(sidecar(&new[0]).is_file());
        let paired = testing::saved_disk(&dir.0, "default", "a");
        assert_eq!(paired.as_ref(), Some(&new[0]));
        sbs.shutdown();
    }
    let sbs = sandboxes(&dir).unwrap();
    let a = sbs.open("a").unwrap();
    assert_eq!(a.opened(), Some(Opened::Restored));
    assert_eq!(read(&a, "/root/f"), "v2\n");
}

#[test]
fn a_woken_sandbox_suspends_and_wakes_again_with_its_disk() {
    let dir = TempDir::new();
    let Some(sbs) = sandboxes_with(&dir, suspending) else {
        return;
    };
    let a = sbs.open("a").unwrap();
    let limit = slack(Duration::from_secs(10));
    let suspended = || eventually(limit, || a.state() == Ok(State::Suspended));
    ok(&a, Cmd::new("echo one > /root/one").root());
    assert!(suspended(), "not suspended within {limit:?}");
    // The run wakes it on a copy of its saved disk; then it is suspended again.
    ok(&a, Cmd::new("echo two > /root/two").root());
    assert!(suspended(), "not suspended again within {limit:?}");
    assert!(live_disks(&dir).is_empty(), "{:?}", live_disks(&dir));
    assert_eq!(saved_disks(&dir).len(), 1, "{:?}", saved_disks(&dir));
    assert_eq!(read(&a, "/root/one"), "one\n");
    assert_eq!(read(&a, "/root/two"), "two\n");
}
