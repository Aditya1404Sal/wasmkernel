// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Saves, restore in a later `Sandboxes`, and the files on disk (L4, §6.10).

mod common;

use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};

use common::{TempDir, TestSet, config, slack, stdout, test_set};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use wasmkernel_sandbox::{
    Config, Error, Info, KernelSet, Limit, Opened, OwnerSpec, Sandboxes, StateView, Who,
};

fn okey(save_key: &str) -> String {
    let hex: String = Sha256::digest(save_key.as_bytes())
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
    hex[..32].to_string()
}

fn sandboxes(set: &TestSet, dir: Option<&Path>, edit: impl FnOnce(&mut Config)) -> Sandboxes {
    let mut c = config(set);
    c.save_dir = dir.map(Path::to_path_buf);
    edit(&mut c);
    Sandboxes::new(c).unwrap()
}

fn owner_dir(root: &Path, save_key: &str) -> PathBuf {
    root.join("v1").join("w").join(okey(save_key))
}

fn json_file(path: &Path) -> Value {
    serde_json::from_slice(&fs::read(path).unwrap()).unwrap()
}

#[test]
fn save_close_open_is_restored_with_its_files() {
    let Some(set) = test_set() else { return };
    let dir = TempDir::new();
    let sbs = sandboxes(&set, Some(&dir.0), |_| {});
    let a = sbs.open("a").unwrap();
    a.write_file("note.txt", b"kept", Who::User).unwrap();
    let stored = a.save().unwrap();
    assert!(stored > 0);
    assert_eq!(
        stored,
        fs::metadata(owner_dir(&dir.0, "default").join("a.kwsnap.zst"))
            .unwrap()
            .len()
    );
    a.close().unwrap();
    let again = sbs.open("a").unwrap();
    assert_eq!(again.opened(), Some(Opened::Restored));
    assert_eq!(again.read_file("note.txt", Who::User).unwrap(), b"kept");
    sbs.shutdown();
}

#[test]
fn a_saved_sandbox_comes_back_in_a_new_sandboxes() {
    let Some(set) = test_set() else { return };
    let dir = TempDir::new();
    let first = sandboxes(&set, Some(&dir.0), |_| {});
    let a = first.open("a").unwrap();
    a.write_file("note.txt", b"across", Who::User).unwrap();
    a.save().unwrap();
    assert_eq!(first.stats().bases_built, 1);
    first.shutdown();
    drop(a);
    drop(first);

    let second = sandboxes(&set, Some(&dir.0), |_| {});
    let a = second.open("a").unwrap();
    assert_eq!(a.opened(), Some(Opened::Restored));
    assert_eq!(a.read_file("note.txt", Who::User).unwrap(), b"across");
    assert_eq!(second.open("b").unwrap().opened(), Some(Opened::Fresh));
    assert_eq!(second.stats().bases_built, 0, "the base came from the file");
    second.shutdown();
}

#[test]
fn save_while_a_command_runs_is_busy() {
    let Some(set) = test_set() else { return };
    let dir = TempDir::new();
    let sbs = sandboxes(&set, Some(&dir.0), |_| {});
    let a = sbs.open("a").unwrap();
    let running = a
        .spawn("sleep 30", wasmkernel_sandbox::Limits::default())
        .unwrap();
    assert_eq!(a.save(), Err(Error::Busy("a command is running".into())));
    assert_eq!(a.interrupt(), Ok(1));
    drop(running);
    // The command's end is seen at once; a later save goes.
    assert!(common::eventually(
        std::time::Duration::from_secs(5),
        || a.save().is_ok()
    ));
    sbs.shutdown();
}

#[test]
fn a_dropped_command_keeps_save_busy_until_its_end() {
    let Some(set) = test_set() else { return };
    let dir = TempDir::new();
    let sbs = sandboxes(&set, Some(&dir.0), |_| {});
    let a = sbs.open("a").unwrap();
    let running = a
        .spawn("sleep 30", wasmkernel_sandbox::Limits::default())
        .unwrap();
    let secs = std::time::Duration::from_secs;
    let seen = common::eventually(slack(secs(2)), || common::ps(&a).contains("sleep 30"));
    assert!(seen, "sleep 30 never showed");
    // The drop starts the group kill; the command is still in the table until its end.
    drop(running);
    assert_eq!(a.save(), Err(Error::Busy("a command is running".into())));
    assert!(common::eventually(slack(secs(10)), || a.save().is_ok()));
    sbs.shutdown();
}

#[test]
fn save_without_a_save_dir_is_not_supported() {
    let Some(set) = test_set() else { return };
    let sbs = sandboxes(&set, None, |_| {});
    let a = sbs.open("a").unwrap();
    assert_eq!(
        a.save(),
        Err(Error::NotSupported("save-dir is not set".into()))
    );
    sbs.shutdown();
}

#[test]
fn delete_saved_removes_the_state() {
    let Some(set) = test_set() else { return };
    let dir = TempDir::new();
    let sbs = sandboxes(&set, Some(&dir.0), |_| {});
    let a = sbs.open("a").unwrap();
    a.save().unwrap();
    a.close().unwrap();
    let folder = owner_dir(&dir.0, "default");
    assert!(folder.join("a.json").is_file());
    sbs.delete_saved("a").unwrap();
    assert!(!folder.join("a.kwsnap.zst").exists());
    assert!(!folder.join("a.json").exists());
    assert_eq!(sbs.open("a").unwrap().opened(), Some(Opened::Fresh));
    sbs.open("a").unwrap().close().unwrap();
    assert_eq!(sbs.delete_saved("a"), Err(Error::NoSavedState));
    sbs.shutdown();

    let none = sandboxes(&set, None, |_| {});
    assert_eq!(
        none.delete_saved("a"),
        Err(Error::NotSupported("save-dir is not set".into()))
    );
    none.shutdown();
}

#[test]
fn past_max_saved_per_owner_is_limit_reached() {
    let Some(set) = test_set() else { return };
    let dir = TempDir::new();
    let sbs = sandboxes(&set, Some(&dir.0), |c| c.limits.max_saved_per_owner = 1);
    let (a, b) = (sbs.open("a").unwrap(), sbs.open("b").unwrap());
    a.save().unwrap();
    assert_eq!(b.save(), Err(Error::LimitReached(Limit::SavedPerOwner)));
    // A name that is saved already is replaced, not counted again.
    a.save().unwrap();
    sbs.delete_saved("a").unwrap();
    b.save().unwrap();
    sbs.shutdown();
}

#[test]
fn list_shows_saved_only_states() {
    let Some(set) = test_set() else { return };
    let dir = TempDir::new();
    let sbs = sandboxes(&set, Some(&dir.0), |_| {});
    let (a, b) = (sbs.open("a").unwrap(), sbs.open("b").unwrap());
    let size = a.save().unwrap();
    b.save().unwrap();
    a.close().unwrap();
    let list = sbs.list().unwrap();
    assert_eq!(list.len(), 2, "{list:?}");
    assert_eq!(
        list[0],
        Info {
            name: "a".into(),
            state: StateView::SavedOnly,
            saved_bytes: Some(size)
        }
    );
    assert_eq!(list[1].name, "b");
    assert_eq!(list[1].state, StateView::Running);
    assert!(list[1].saved_bytes.is_some());
    sbs.shutdown();
}

#[test]
fn the_layout_is_v1() {
    let Some(set) = test_set() else { return };
    let dir = TempDir::new();
    let sbs = sandboxes(&set, Some(&dir.0), |_| {});
    let a = sbs.open("a").unwrap();
    let stored = a.save().unwrap();

    let bases: Vec<String> = fs::read_dir(dir.0.join("v1").join("base"))
        .unwrap()
        .map(|e| e.unwrap().file_name().into_string().unwrap())
        .collect();
    let snap = bases
        .iter()
        .find(|f| f.ends_with(".kwsnap.zst"))
        .expect("the base file");
    let key = snap.strip_suffix(".kwsnap.zst").unwrap();
    assert_eq!(key.len(), 64, "{snap}");
    assert!(bases.contains(&format!("{key}.json")), "{bases:?}");
    assert_eq!(bases.len(), 2, "{bases:?}");
    let base_meta = json_file(&dir.0.join("v1").join("base").join(format!("{key}.json")));
    assert_eq!(base_meta["format"], 1);
    assert_eq!(base_meta["prepare"], "");

    let folder = owner_dir(&dir.0, "default");
    let bytes = fs::read(folder.join("a.kwsnap.zst")).unwrap();
    assert_eq!(bytes[..4], [0x28, 0xB5, 0x2F, 0xFD]);
    let kernels = KernelSet::from_dir(&set.dir).unwrap();
    let meta = json_file(&folder.join("a.json"));
    let at = meta["saved_at"].as_str().unwrap();
    assert!(
        at.len() == 20 && at.ends_with('Z') && at.as_bytes()[10] == b'T',
        "{at}"
    );
    let mut expect = json!({
        "format": 1,
        "sandbox": "a",
        "kernel_sha256": kernels.kernel_sha256(),
        "image_sha256": kernels.image_sha256(),
        "cpus": set.cpus,
        "memory_mib": 512,
        "stored_bytes": stored,
    });
    let got = meta.as_object().unwrap();
    for (k, v) in expect.as_object_mut().unwrap().iter() {
        assert_eq!(got.get(k), Some(v), "{k}");
    }
    assert!(got["raw_bytes"].as_u64().unwrap() > stored);
    let mut keys: Vec<&str> = got.keys().map(String::as_str).collect();
    keys.sort_unstable();
    assert_eq!(
        keys,
        [
            "cpus",
            "format",
            "image_sha256",
            "kernel_sha256",
            "memory_mib",
            "raw_bytes",
            "sandbox",
            "saved_at",
            "stored_bytes"
        ]
    );
    assert_eq!(json_file(&folder.join("_workload.json")), json!({}));
    sbs.shutdown();
}

#[test]
fn the_plugin_key_writes_part_1s_paths() {
    let Some(set) = test_set() else { return };
    let dir = TempDir::new();
    let sbs = sandboxes(&set, Some(&dir.0), |_| {});
    let owner = sbs
        .owner(OwnerSpec {
            save_key: "default\ndev".into(),
            labels: vec![
                ("namespace".into(), "default".into()),
                ("workload".into(), "dev".into()),
            ],
        })
        .unwrap();
    owner.open("a").unwrap().save().unwrap();
    let folder = owner_dir(&dir.0, "default\ndev");
    assert_eq!(
        folder.file_name().unwrap().to_str().unwrap(),
        okey("default\ndev")
    );
    assert_eq!(
        json_file(&folder.join("_workload.json")),
        json!({"namespace": "default", "workload": "dev"})
    );
    let meta = json_file(&folder.join("a.json"));
    assert_eq!(meta["namespace"], "default");
    assert_eq!(meta["workload"], "dev");
    assert_eq!(meta["sandbox"], "a");
    sbs.shutdown();
}

#[test]
fn a_sandbox_named_workload_keeps_the_marker() {
    let Some(set) = test_set() else { return };
    let dir = TempDir::new();
    let sbs = sandboxes(&set, Some(&dir.0), |_| {});
    let owner = sbs
        .owner(OwnerSpec {
            save_key: "default\ndev".into(),
            labels: vec![("workload".into(), "dev".into())],
        })
        .unwrap();
    owner.open("workload").unwrap().save().unwrap();
    let folder = owner_dir(&dir.0, "default\ndev");
    assert_eq!(
        json_file(&folder.join("_workload.json")),
        json!({"workload": "dev"})
    );
    assert_eq!(
        json_file(&folder.join("workload.json"))["sandbox"],
        "workload"
    );
    assert!(folder.join("workload.kwsnap.zst").is_file());
    sbs.shutdown();
}

#[test]
fn a_failed_save_keeps_the_previous_file() {
    let Some(set) = test_set() else { return };
    let dir = TempDir::new();
    let sbs = sandboxes(&set, Some(&dir.0), |_| {});
    let a = sbs.open("a").unwrap();
    a.write_file("note.txt", b"first", Who::User).unwrap();
    let stored = a.save().unwrap();
    let folder = owner_dir(&dir.0, "default");
    let before = fs::read(folder.join("a.kwsnap.zst")).unwrap();

    a.write_file("note.txt", b"second", Who::User).unwrap();
    fs::set_permissions(&folder, fs::Permissions::from_mode(0o500)).unwrap();
    let probe = folder.join("probe");
    let writable = fs::write(&probe, b"x").is_ok();
    let failed = a.save();
    fs::set_permissions(&folder, fs::Permissions::from_mode(0o700)).unwrap();
    if writable {
        let _ = fs::remove_file(&probe);
        eprintln!("not run as an ordinary user: the folder mode does not stop a root writer");
        sbs.shutdown();
        return;
    }
    assert!(
        matches!(failed, Err(Error::Other(ref t)) if t.contains("the save failed")),
        "{failed:?}"
    );
    assert_eq!(fs::read(folder.join("a.kwsnap.zst")).unwrap(), before);
    assert_eq!(
        fs::metadata(folder.join("a.kwsnap.zst")).unwrap().len(),
        stored
    );
    a.close().unwrap();
    let again = sbs.open("a").unwrap();
    assert_eq!(again.opened(), Some(Opened::Restored));
    assert_eq!(again.read_file("note.txt", Who::User).unwrap(), b"first");
    sbs.shutdown();
}

#[test]
fn a_save_from_another_cpu_count_is_restore_failed_and_kept() {
    let Some(set) = test_set() else { return };
    let dir = TempDir::new();
    let first = sandboxes(&set, Some(&dir.0), |_| {});
    let a = first.open("a").unwrap();
    let stored = a.save().unwrap();
    first.shutdown();
    drop(a);
    drop(first);

    let other = if set.cpus == 1 { 2 } else { 1 };
    let second = sandboxes(&set, Some(&dir.0), |c| c.cpus = other);
    let err = second.open("a").unwrap_err();
    assert!(matches!(err, Error::RestoreFailed(_)), "{err:?}");
    assert_eq!(second.stats().live, 0);
    let list = second.list().unwrap();
    assert_eq!(
        list,
        [Info {
            name: "a".into(),
            state: StateView::SavedOnly,
            saved_bytes: Some(stored)
        }]
    );
    // The file stays, so the right config restores it.
    second.shutdown();
    let third = sandboxes(&set, Some(&dir.0), |_| {});
    assert_eq!(third.open("a").unwrap().opened(), Some(Opened::Restored));
    third.shutdown();
}

#[test]
fn a_file_that_does_not_decode_is_restore_failed_and_kept() {
    let Some(set) = test_set() else { return };
    let dir = TempDir::new();
    let sbs = sandboxes(&set, Some(&dir.0), |_| {});
    let folder = owner_dir(&dir.0, "default");
    fs::create_dir_all(&folder).unwrap();
    fs::write(folder.join("a.kwsnap.zst"), b"not a snapshot").unwrap();
    let err = sbs.open("a").unwrap_err();
    assert!(matches!(err, Error::RestoreFailed(_)), "{err:?}");
    assert!(folder.join("a.kwsnap.zst").is_file());
    assert_eq!(sbs.stats().live, 0);
    sbs.shutdown();
}

#[test]
fn the_state_comes_back_after_save_and_restore() {
    let Some(set) = test_set() else { return };
    let dir = TempDir::new();
    let sbs = sandboxes(&set, Some(&dir.0), |_| {});
    let a = sbs.open("a").unwrap();
    stdout(&a, "cd /tmp && export KEPT=yes");
    a.save().unwrap();
    a.close().unwrap();
    let again = sbs.open("a").unwrap();
    assert_eq!(again.opened(), Some(Opened::Restored));
    assert_eq!(stdout(&again, "pwd; echo $KEPT"), "/tmp\nyes\n");
    sbs.shutdown();
}

#[test]
fn a_corrupt_base_file_is_rebuilt_and_written_again() {
    let Some(set) = test_set() else { return };
    let dir = TempDir::new();
    let first = sandboxes(&set, Some(&dir.0), |_| {});
    first.prepare().unwrap();
    first.shutdown();
    let base_dir = dir.0.join("v1").join("base");
    let file = fs::read_dir(&base_dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .find(|p| p.to_string_lossy().ends_with(".kwsnap.zst"))
        .unwrap();
    fs::write(&file, b"broken").unwrap();
    let second = sandboxes(&set, Some(&dir.0), |_| {});
    second.prepare().unwrap();
    assert_eq!(second.stats().bases_built, 1);
    assert_eq!(fs::read(&file).unwrap()[..4], [0x28, 0xB5, 0x2F, 0xFD]);
    second.shutdown();
}
