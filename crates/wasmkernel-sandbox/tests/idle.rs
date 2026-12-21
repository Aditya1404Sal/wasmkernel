// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Idle suspend and stop (L10, §6.6): a sandbox with no command and no call for `idle.timeout`
//! gives back its slot and memory, and comes back on the next call.

mod common;

use std::fmt;
use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::sync::{Mutex, MutexGuard, OnceLock, PoisonError};
use std::time::{Duration, Instant};

use common::{TempDir, TestSet, config, eventually, live_drops_to, slack, stdout, test_set};
use tracing::field::{Field, Visit};
use tracing::span::{Attributes, Id, Record};
use tracing::{Event, Level, Metadata, Subscriber};
use wasmkernel_sandbox::{
    Cmd, Config, Error, Exit, Idle, IdleAction, Info, Limits, Opened, OwnerSpec, Sandboxes, State,
    StateView, Who,
};

const IDLE: Duration = Duration::from_secs(2);

fn sandboxes(set: &TestSet, dir: Option<&Path>, edit: impl FnOnce(&mut Config)) -> Sandboxes {
    let mut c = config(set);
    c.save_dir = dir.map(Path::to_path_buf);
    c.idle = Idle {
        timeout: Some(IDLE),
        action: IdleAction::Suspend,
    };
    edit(&mut c);
    Sandboxes::new(c).unwrap()
}

fn info(sbs: &Sandboxes, name: &str) -> Option<Info> {
    sbs.list().unwrap().into_iter().find(|i| i.name == name)
}

fn listed(sbs: &Sandboxes, name: &str) -> Option<StateView> {
    info(sbs, name).map(|i| i.state)
}

/// When `list` first shows `name` as `want`, looked at every 20 ms for up to `slack(5 s)`.
fn listed_as(sbs: &Sandboxes, name: &str, want: StateView) -> Instant {
    let limit = slack(Duration::from_secs(5));
    assert!(
        eventually(limit, || listed(sbs, name) == Some(want)),
        "{name} not {want:?} within {limit:?}: {:?}",
        sbs.list()
    );
    Instant::now()
}

/// The only owner folder under `root` (the default owner's).
fn owner_dir(root: &Path) -> PathBuf {
    let mut dirs = fs::read_dir(root.join("v1").join("w")).unwrap();
    dirs.next().unwrap().unwrap().path()
}

static WARNED: Mutex<Vec<String>> = Mutex::new(Vec::new());

fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(PoisonError::into_inner)
}

/// Keeps every WARN line's message, for the whole test process.
struct Warnings;

#[derive(Default)]
struct Message(String);

impl Visit for Message {
    fn record_debug(&mut self, field: &Field, value: &dyn fmt::Debug) {
        if field.name() == "message" {
            self.0 = format!("{value:?}");
        }
    }
}

impl Subscriber for Warnings {
    fn enabled(&self, metadata: &Metadata<'_>) -> bool {
        *metadata.level() <= Level::WARN
    }

    fn new_span(&self, _: &Attributes<'_>) -> Id {
        Id::from_u64(1)
    }

    fn record(&self, _: &Id, _: &Record<'_>) {}

    fn record_follows_from(&self, _: &Id, _: &Id) {}

    fn event(&self, event: &Event<'_>) {
        let mut message = Message::default();
        event.record(&mut message);
        lock(&WARNED).push(message.0);
    }

    fn enter(&self, _: &Id) {}

    fn exit(&self, _: &Id) {}
}

fn record_warnings() {
    static INSTALLED: OnceLock<()> = OnceLock::new();
    INSTALLED.get_or_init(|| tracing::subscriber::set_global_default(Warnings).unwrap());
}

/// The warn lines that start with `prefix: ` and contain `text`.
fn warned(prefix: &str, text: &str) -> usize {
    let start = format!("{prefix}: ");
    lock(&WARNED)
        .iter()
        .filter(|m| m.starts_with(&start) && m.contains(text))
        .count()
}

#[test]
fn an_idle_sandbox_is_suspended_and_comes_back_on_the_next_call() {
    let Some(set) = test_set() else { return };
    let dir = TempDir::new();
    let sbs = sandboxes(&set, Some(&dir.0), |_| {});
    let a = sbs.open("a").unwrap();
    let before = Instant::now();
    a.write_file("f", b"kept", Who::User).unwrap();
    let after = Instant::now();
    assert_eq!(sbs.stats().live, 1);

    // No call from here on: only `list` and `stats` look.
    let at = listed_as(&sbs, "a", StateView::Suspended);
    eprintln!("IDLE suspended {:?} after the call", at - after);
    assert!(
        at - before >= IDLE,
        "suspended {:?} after the call",
        at - before
    );
    let bound = slack(Duration::from_secs(3));
    assert!(
        at - after <= bound,
        "suspended {:?} after the call",
        at - after
    );
    live_drops_to(&sbs, 0);
    assert!(info(&sbs, "a").unwrap().saved_bytes.is_some());
    assert_eq!(a.state().unwrap(), State::Suspended);

    assert_eq!(stdout(&a, "cat f"), "kept");
    assert_eq!(a.state().unwrap(), State::Running);
    assert_eq!(sbs.stats().live, 1);
    sbs.shutdown();
}

#[test]
fn idle_action_stop_ends_the_sandbox() {
    let Some(set) = test_set() else { return };
    let dir = TempDir::new();
    let sbs = sandboxes(&set, Some(&dir.0), |c| c.idle.action = IdleAction::Stop);
    let a = sbs.open("a").unwrap();
    listed_as(&sbs, "a", StateView::Ended);
    live_drops_to(&sbs, 0);
    assert_eq!(info(&sbs, "a").unwrap().saved_bytes, None);
    assert_eq!(
        a.run("true", Limits::default()),
        Err(Error::SandboxEnded("idle".into()))
    );
    assert_eq!(a.state().unwrap(), State::Ended("idle".into()));
    assert_eq!(sbs.open("a").unwrap().opened(), Some(Opened::Fresh));
    sbs.shutdown();
}

#[test]
fn without_a_save_dir_idle_stops() {
    let Some(set) = test_set() else { return };
    let sbs = sandboxes(&set, None, |_| {});
    let a = sbs.open("a").unwrap();
    listed_as(&sbs, "a", StateView::Ended);
    live_drops_to(&sbs, 0);
    assert_eq!(
        a.read_file("f", Who::User),
        Err(Error::SandboxEnded("idle".into()))
    );
    sbs.shutdown();
}

#[test]
fn a_running_command_keeps_the_sandbox_awake() {
    let Some(set) = test_set() else { return };
    let dir = TempDir::new();
    let sbs = sandboxes(&set, Some(&dir.0), |_| {});
    let a = sbs.open("a").unwrap();
    let out = a.run("sleep 5; echo done", Limits::default()).unwrap();
    assert_eq!(
        (out.exit, out.stdout.as_slice()),
        (Exit::Status(0), &b"done\n"[..])
    );
    assert_eq!(listed(&sbs, "a"), Some(StateView::Running));
    assert_eq!(sbs.stats().live, 1);
    // The idle time counts from the command's end.
    listed_as(&sbs, "a", StateView::Suspended);
    sbs.shutdown();
}

#[test]
fn the_idle_suspend_replaces_the_last_save() {
    let Some(set) = test_set() else { return };
    let dir = TempDir::new();
    let first = sandboxes(&set, Some(&dir.0), |_| {});
    let a = first.open("a").unwrap();
    stdout(&a, "echo v1 > f");
    a.save().unwrap();
    stdout(&a, "echo v2 > f");
    listed_as(&first, "a", StateView::Suspended);
    first.shutdown();
    drop(a);
    drop(first);

    let second = sandboxes(&set, Some(&dir.0), |_| {});
    let a = second.open("a").unwrap();
    assert_eq!(a.opened(), Some(Opened::Restored));
    assert_eq!(stdout(&a, "cat f"), "v2\n");
    second.shutdown();
}

#[test]
fn an_idle_suspend_past_max_saved_keeps_it_running() {
    let Some(set) = test_set() else { return };
    record_warnings();
    let dir = TempDir::new();
    let prefix = "idle-max-saved";
    let sbs = sandboxes(&set, Some(&dir.0), |c| {
        c.limits.max_saved_per_owner = 1;
        c.log_prefix = prefix.into();
    });
    let x = sbs.open("x").unwrap();
    x.save().unwrap();
    x.close().unwrap();
    let b = sbs.open("b").unwrap();
    let limit = slack(Duration::from_secs(5));
    assert!(
        eventually(limit, || warned(prefix, "max_saved_per_owner") > 0),
        "no warn line within {limit:?}"
    );
    assert_eq!(warned(prefix, "max_saved_per_owner"), 1);
    assert_eq!(b.state().unwrap(), State::Running);
    assert_eq!(sbs.stats().live, 1);
    assert_eq!(listed(&sbs, "x"), Some(StateView::SavedOnly));
    assert_eq!(stdout(&b, "echo ok"), "ok\n");
    sbs.shutdown();
}

#[test]
fn a_failed_idle_save_keeps_the_sandbox_running() {
    let Some(set) = test_set() else { return };
    record_warnings();
    let dir = TempDir::new();
    let prefix = "idle-failed-save";
    let sbs = sandboxes(&set, Some(&dir.0), |c| c.log_prefix = prefix.into());
    let a = sbs.open("a").unwrap();
    a.write_file("f", b"first", Who::User).unwrap();
    a.save().unwrap();
    a.write_file("f", b"second", Who::User).unwrap();
    let folder = owner_dir(&dir.0);
    fs::set_permissions(&folder, fs::Permissions::from_mode(0o500)).unwrap();
    let probe = folder.join("probe");
    if fs::write(&probe, b"x").is_ok() {
        let _ = fs::remove_file(&probe);
        fs::set_permissions(&folder, fs::Permissions::from_mode(0o700)).unwrap();
        eprintln!("not run as an ordinary user: the folder mode does not stop a root writer");
        sbs.shutdown();
        return;
    }
    let limit = slack(Duration::from_secs(5));
    let failed = eventually(limit, || warned(prefix, "the suspend failed") > 0);
    fs::set_permissions(&folder, fs::Permissions::from_mode(0o700)).unwrap();
    assert!(failed, "no warn line within {limit:?}");
    assert_eq!(a.state().unwrap(), State::Running);
    assert_eq!(a.read_file("f", Who::User).unwrap(), b"second");
    sbs.shutdown();
}

/// The data disks (`*.kwdisk`) under `dir`.
fn kwdisks(dir: &Path) -> Vec<PathBuf> {
    let mut found = Vec::new();
    let mut stack = vec![dir.to_path_buf()];
    while let Some(d) = stack.pop() {
        for e in fs::read_dir(d).into_iter().flatten().flatten() {
            match e.path().is_dir() {
                true => stack.push(e.path()),
                false if e.file_name().to_string_lossy().ends_with(".kwdisk") => {
                    found.push(e.path());
                }
                false => {}
            }
        }
    }
    found
}

/// A suspend whose write fails after the live disk moved: the disk moves back, and the sandbox
/// starts again on it from the suspend's snapshot.
#[test]
fn a_failed_suspend_with_a_data_disk_runs_on_its_live_disk() {
    let Some(set) = test_set() else { return };
    record_warnings();
    let dir = TempDir::new();
    let prefix = "idle-failed-disk";
    let sbs = sandboxes(&set, Some(&dir.0), |c| {
        c.log_prefix = prefix.into();
        c.data_disk_mib = Some(1024);
    });
    let a = sbs.open("a").unwrap();
    stdout(&a, Cmd::new("echo first > /root/f").root());
    a.save().unwrap();
    stdout(&a, Cmd::new("echo second > /root/f").root());
    let folder = owner_dir(&dir.0);
    // A folder where the snapshot goes: its write fails after the disk moved, before the commit.
    let snap = folder.join("a.kwsnap.zst");
    fs::remove_file(&snap).unwrap();
    fs::create_dir(&snap).unwrap();
    let limit = slack(Duration::from_secs(5));
    let failed = eventually(limit, || warned(prefix, "the suspend failed") > 0);
    assert!(failed, "no warn line within {limit:?}");
    // A use, so no second suspend starts while the files are looked at.
    assert_eq!(stdout(&a, Cmd::new("cat /root/f").root()), "second\n");
    assert_eq!(a.state().unwrap(), State::Running);
    let (saved, live) = (kwdisks(&folder), kwdisks(&dir.0.join("v1").join("live")));
    assert_eq!((saved.len(), live.len()), (1, 1), "{saved:?} {live:?}");
    fs::remove_dir(&snap).unwrap();
    sbs.shutdown();
}

#[test]
fn save_close_and_delete_saved_of_a_suspended_sandbox() {
    let Some(set) = test_set() else { return };
    let dir = TempDir::new();
    let sbs = sandboxes(&set, Some(&dir.0), |_| {});
    let a = sbs.open("a").unwrap();
    let b = sbs.open("b").unwrap();
    stdout(&b, "echo kept > f");
    listed_as(&sbs, "a", StateView::Suspended);
    listed_as(&sbs, "b", StateView::Suspended);

    // A save answers its file's size and does not wake it.
    let size = info(&sbs, "a").unwrap().saved_bytes;
    assert_eq!(a.save().ok(), size);
    assert_eq!(a.state().unwrap(), State::Suspended);
    live_drops_to(&sbs, 0);

    // A close keeps its saved state.
    b.close().unwrap();
    assert_eq!(listed(&sbs, "b"), Some(StateView::SavedOnly));
    let b = sbs.open("b").unwrap();
    assert_eq!(b.opened(), Some(Opened::Restored));
    assert_eq!(stdout(&b, "cat f"), "kept\n");

    // `delete_saved` takes the suspended sandbox with its state.
    sbs.delete_saved("a").unwrap();
    assert_eq!(listed(&sbs, "a"), None);
    assert_eq!(a.run("true", Limits::default()), Err(Error::NoSuchSandbox));
    assert_eq!(sbs.open("a").unwrap().opened(), Some(Opened::Fresh));
    sbs.shutdown();
}

#[test]
fn a_named_handle_restores_a_suspended_sandbox() {
    let Some(set) = test_set() else { return };
    let dir = TempDir::new();
    let sbs = sandboxes(&set, Some(&dir.0), |_| {});
    let spec = OwnerSpec {
        save_key: "named".into(),
        labels: Vec::new(),
    };
    let owner = sbs.owner(spec).unwrap();
    stdout(&owner.open("a").unwrap(), "echo kept > f");
    let a = owner.named("a");
    let limit = slack(Duration::from_secs(5));
    assert!(
        eventually(limit, || a.state() == Ok(State::Suspended)),
        "a not suspended within {limit:?}"
    );
    live_drops_to(&sbs, 0);
    assert_eq!(stdout(&a, "cat f"), "kept\n");
    assert_eq!(a.state(), Ok(State::Running));
    assert_eq!(sbs.stats().live, 1);
    sbs.shutdown();
}
