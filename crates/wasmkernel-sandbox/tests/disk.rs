// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The data disk of the base and of each sandbox.

mod common;

use common::{TempDir, config, test_set};
use wasmkernel_sandbox::{Cmd, Exit, Limits, Sandboxes};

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
    assert_eq!(before.len(), 1, "{before:?}");
    assert_eq!(after.len(), 2, "{after:?}");
    assert!(
        after.contains(&before[0]) && after.iter().all(|n| n.starts_with("a.")),
        "{after:?}"
    );
}
