// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! A base shared through `base_dir`: one process builds it there, others only read it.

mod common;

use std::fs;
use std::os::unix::fs::{MetadataExt, PermissionsExt};
use std::path::{Path, PathBuf};

use common::{TempDir, config, stdout, test_set};
use wasmkernel_sandbox::{Cmd, Config, Error, Opened, Sandboxes};

/// Each file and folder under `dir`: its path in it, length, modification time and mode.
fn tree(dir: &Path) -> Vec<(PathBuf, u64, (i64, i64), u32)> {
    let mut out = Vec::new();
    let mut stack = vec![dir.to_path_buf()];
    while let Some(d) = stack.pop() {
        for e in fs::read_dir(&d).unwrap().flatten() {
            let md = fs::symlink_metadata(e.path()).unwrap();
            let at = e.path().strip_prefix(dir).unwrap().to_path_buf();
            out.push((
                at,
                md.len(),
                (md.mtime(), md.mtime_nsec()),
                md.mode() & 0o7777,
            ));
            if md.is_dir() {
                stack.push(e.path());
            }
        }
    }
    out.sort();
    out
}

/// Sets every folder under `dir`, and `dir`, to `mode`.
fn folders(dir: &Path, mode: u32) {
    let mut stack = vec![dir.to_path_buf()];
    while let Some(d) = stack.pop() {
        for e in fs::read_dir(&d).unwrap().flatten() {
            if e.path().is_dir() {
                stack.push(e.path());
            }
        }
        fs::set_permissions(&d, fs::Permissions::from_mode(mode)).unwrap();
    }
}

/// A config with a data disk whose base lives in `bases`.
fn shared(c: Config, saves: &Path, bases: &Path, build_base: bool) -> Config {
    Config {
        save_dir: Some(saves.to_path_buf()),
        base_dir: Some(bases.to_path_buf()),
        build_base,
        data_disk_mib: Some(1024),
        ..c
    }
}

#[test]
fn a_missing_shared_base_is_no_base() {
    let Some(set) = test_set() else { return };
    let (saves, bases) = (TempDir::new(), TempDir::new());
    let sbs = Sandboxes::new(shared(config(&set), &saves.0, &bases.0, false)).unwrap();
    let e = sbs.prepare().unwrap_err();
    assert!(matches!(&e, Error::NoBase(key) if key.len() == 64), "{e:?}");
    assert_eq!(e.to_string(), "no-base: no base for this profile");
    let e = sbs.open("a").map(drop).unwrap_err();
    assert!(matches!(e, Error::NoBase(_)), "{e:?}");
    assert_eq!(sbs.stats().bases_built, 0);
    assert!(tree(&bases.0).is_empty(), "{:?}", tree(&bases.0));
    sbs.shutdown();
}

#[test]
fn a_base_in_base_dir_is_used_and_not_written() {
    let Some(set) = test_set() else { return };
    let (built, saves, bases) = (TempDir::new(), TempDir::new(), TempDir::new());
    // The builder's process writes the base into the shared folder, not into its save folder.
    let builder = Sandboxes::new(shared(config(&set), &built.0, &bases.0, true)).unwrap();
    builder.prepare().unwrap();
    builder.shutdown();
    drop(builder);
    let mut names: Vec<String> = fs::read_dir(bases.0.join("v1/base"))
        .unwrap()
        .map(|e| e.unwrap().file_name().into_string().unwrap())
        .map(|n| n.split_once('.').unwrap().1.to_string())
        .collect();
    names.sort();
    assert_eq!(names, ["json", "kwdisk", "kwdisk.kwsnap", "kwsnap.zst"]);
    assert!(!built.0.join("v1/base").exists());

    // Another process reads it from the folder made read only, and changes nothing there.
    folders(&bases.0, 0o555);
    let before = tree(&bases.0);
    let sbs = Sandboxes::new(shared(config(&set), &saves.0, &bases.0, false)).unwrap();
    sbs.prepare().unwrap();
    let sb = sbs.open("a").unwrap();
    assert_eq!(sb.opened(), Some(Opened::Fresh));
    let write = Cmd::new("echo shared > /root/f && cat /root/f").root();
    assert_eq!(stdout(&sb, write), "shared\n");
    assert!(sb.save().unwrap() > 0);
    assert_eq!(sbs.stats().bases_built, 0);
    sbs.shutdown();
    assert_eq!(tree(&bases.0), before);
    folders(&bases.0, 0o700);
}

#[test]
fn precompile_writes_a_cache_that_a_sandbox_loads() {
    let Some(set) = test_set() else { return };
    let (t, saves) = (TempDir::new(), TempDir::new());
    let cache = t.0.join("shared/cache");
    let c = Config {
        cache_dir: Some(cache.clone()),
        save_dir: Some(saves.0.clone()),
        ..config(&set)
    };
    let file = Sandboxes::precompile(c.clone()).unwrap();
    assert_eq!(file.parent(), Some(cache.as_path()));
    let mode = |p: &Path| fs::metadata(p).unwrap().mode() & 0o7777;
    assert_eq!(
        (mode(&t.0.join("shared")), mode(&cache), mode(&file)),
        (0o755, 0o755, 0o644)
    );
    let before = tree(&cache);
    assert_eq!(Sandboxes::precompile(c.clone()).unwrap(), file);
    // A sandbox of the same config loads that file and writes no other.
    let sbs = Sandboxes::new(c).unwrap();
    let sb = sbs.open("a").unwrap();
    assert_eq!(stdout(&sb, "echo up"), "up\n");
    sbs.shutdown();
    assert_eq!(tree(&cache), before);
}
