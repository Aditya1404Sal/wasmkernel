// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The pod's shared bases: built once per profile by a `wasmkernel-server builder` process,
//! installed by the supervisor, read by every account's worker. The rig is `pod`'s; its workers
//! run unconfined unless `WASMKERNEL_TEST_CONFINE=1`. Every test needs the kernel set.

mod pod;

use std::fs::{self, File};
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Barrier};
use std::thread;
use std::time::{Duration, Instant};

use wasmkernel_server::bases::NO_SPACE;
use wasmkernel_server::caller::Caller;
use wasmkernel_server::service::ServiceError;
use wasmkernel_server::testing::FAIL_BASE_INSTALL;

use pod::*;

/// A rig on the kernel set, `None` after the skip line when there is none.
fn rig(state: Option<PathBuf>) -> Option<Rig> {
    let Some(set) = std::env::var_os("WASMKERNEL_TEST_SET") else {
        eprintln!("skipped: set WASMKERNEL_TEST_SET");
        return None;
    };
    Some(Rig::shaped(Shape {
        set: Some(Path::new(&set)),
        idle_secs: 600,
        state,
        ..Shape::default()
    }))
}

/// Every file and folder under `dir`, as relative paths; none when it is missing.
fn tree(dir: &Path) -> Vec<String> {
    let mut found = Vec::new();
    let mut todo = vec![dir.to_path_buf()];
    while let Some(d) = todo.pop() {
        let Ok(entries) = fs::read_dir(&d) else {
            continue;
        };
        for e in entries {
            let path = e.unwrap().path();
            found.push(path.strip_prefix(dir).unwrap().display().to_string());
            if path.is_dir() {
                todo.push(path);
            }
        }
    }
    found.sort();
    found
}

/// `builds/` holds only the builders' own folder, empty: each builder removed its build.
fn no_build_left(rig: &Rig) {
    let builder = if confined() { 9_999 } else { euid() };
    assert_eq!(tree(&rig.pod_dir.join("builds")), [builder.to_string()]);
}

/// A caller of a new account, `name`, on `test-b`'s plan.
fn new_account(rig: &Rig, name: &str) -> Caller {
    Caller {
        account: name.into(),
        ..rig.account("test-b")
    }
}

#[test]
fn two_first_creates_share_one_base_build() {
    let Some(rig) = rig(None) else { return };
    let svc = rig.router();
    let (app, stop, served) = serve_api(&rig, &svc);
    // Two accounts, two new workers, one new profile, at once.
    let start = Arc::new(Barrier::new(2));
    let creates: Vec<_> = ["test-a", "test-b"]
        .into_iter()
        .map(|account| {
            let start = start.clone();
            thread::spawn(move || {
                start.wait();
                post_as(account, app, "/v1/sandboxes", r#"{"name": "t"}"#, None)
            })
        })
        .collect();
    for create in creates {
        let (status, body) = create.join().unwrap();
        assert_eq!(status, 201, "{body}");
    }
    assert_eq!(rig.pod.sup.builds(), 1);
    assert!(rig.worker_of("test-a").is_some() && rig.worker_of("test-b").is_some());
    // The base is the supervisor's, 0644 in 0755 folders; no builder folder is left.
    let bases = rig.pod_dir.join("shared/bases/v1/base");
    let files = tree(&bases);
    assert_eq!(files.len(), 4, "{files:?}");
    for name in &files {
        assert_eq!(mode_of(&bases.join(name)), 0o644, "{name}");
    }
    assert_eq!(mode_of(&bases), 0o755);
    no_build_left(&rig);
    let _ = stop.send(());
    rig.rt.block_on(served).unwrap().unwrap();
}

/// Fills the file system of `dir` up to `left` bytes, with the file `fill`.
fn fill_up(fill: &Path, left: u64) -> io::Result<()> {
    let mut f = File::create(fill)?;
    let block = vec![1u8; 1 << 20];
    let mut written = 0u64;
    loop {
        match f.write_all(&block) {
            Ok(()) => written += block.len() as u64,
            Err(e) if e.raw_os_error() == Some(28) => break,
            Err(e) => return Err(e),
        }
    }
    f.set_len(written.saturating_sub(left))?;
    f.sync_all()
}

#[test]
fn a_failed_base_build_installs_nothing() {
    // On Linux a small tmpfs at /small (the container's): the build finds it full. Elsewhere the
    // install fails through the hook, as on a full volume.
    let small = Path::new("/small");
    let on_small = cfg!(target_os = "linux") && small.is_dir();
    let state = on_small.then(|| small.join(format!("pod-{}", std::process::id())));
    let Some(rig) = rig(state.clone()) else {
        return;
    };
    let bases = rig.pod_dir.join("shared/bases");
    let fill = small.join(format!("fill-{}", std::process::id()));
    if on_small {
        fill_up(&fill, 1 << 20).unwrap();
        eprintln!("a full volume: tmpfs /small, 1 MiB left");
    } else {
        FAIL_BASE_INSTALL.arm(&bases);
        eprintln!("a full volume: the hook testing::FAIL_BASE_INSTALL");
    }
    let before = tree(&bases);
    let svc = rig.router();
    let e = svc.create(&rig.account("test-a"), named("t")).unwrap_err();
    assert_eq!(e, ServiceError::ServerFull(NO_SPACE.into()));
    assert_eq!(tree(&bases), before);
    assert!(!FAIL_BASE_INSTALL.armed(&bases));
    // The builder's own folder went with it.
    no_build_left(&rig);
    // The router's HTTP answer: 503 server-full.
    let (app, stop, served) = serve_api(&rig, &svc);
    if !on_small {
        FAIL_BASE_INSTALL.arm(&bases);
    }
    let (status, body) = post(app, "/v1/sandboxes", r#"{"name": "u"}"#, None);
    assert_eq!(status, 503, "{body}");
    assert_eq!(body["error"]["kind"], "server-full");
    assert!(
        body["error"]["message"]
            .as_str()
            .unwrap()
            .contains("no space"),
        "{body}"
    );
    assert_eq!(tree(&bases), before);
    let _ = stop.send(());
    rig.rt.block_on(served).unwrap().unwrap();
    drop(rig);
    let _ = fs::remove_file(&fill);
    if let Some(state) = state {
        let _ = fs::remove_dir_all(state);
    }
}

#[test]
fn a_second_accounts_first_create_takes_under_100_ms() {
    let Some(rig) = rig(None) else { return };
    let svc = rig.router();
    // The base exists: the first account's create built it.
    svc.create(&rig.account("test-a"), named("t")).unwrap();
    assert_eq!(rig.pod.sup.builds(), 1);
    let mut took: Vec<Duration> = (1..=5)
        .map(|n| {
            let caller = new_account(&rig, &format!("new-{n}"));
            let begun = Instant::now();
            svc.create(&caller, named("t")).unwrap();
            let took = begun.elapsed();
            assert!(rig.worker_of(&caller.account).is_some());
            took
        })
        .collect();
    assert_eq!(rig.pod.sup.builds(), 1);
    took.sort();
    let median = took[2];
    eprintln!("FIRST-CREATE: median {median:?} of 5 new accounts: {took:?}");
    // The bar holds in a timed run (`locks.sh timed`); a loaded suite run only prints it.
    if std::env::var_os("WASMKERNEL_TEST_TIMED").is_some_and(|v| v == "1") {
        assert!(median < Duration::from_millis(100), "median {median:?}");
    }
}

/// This test process's children that are builders of `rig`.
fn builders(rig: &Rig) -> Vec<String> {
    let out = std::process::Command::new("ps")
        .args(["-A", "-ww", "-o", "ppid=,command="])
        .output()
        .unwrap();
    let (me, config) = (
        std::process::id().to_string(),
        rig.config.display().to_string(),
    );
    String::from_utf8_lossy(&out.stdout)
        .lines()
        .filter(|l| l.split_whitespace().next() == Some(me.as_str()))
        .filter(|l| l.contains(" builder ") && l.contains(&config))
        .map(str::to_string)
        .collect()
}

/// Waits until `done` holds, for up to `within`; whether it held.
fn within(within: Duration, done: impl Fn() -> bool) -> bool {
    let until = Instant::now() + within;
    while Instant::now() < until {
        if done() {
            return true;
        }
        thread::sleep(Duration::from_millis(50));
    }
    done()
}

#[test]
fn a_warm_base_is_built_at_start_and_kept_across_restarts() {
    let Some(set) = std::env::var_os("WASMKERNEL_TEST_SET") else {
        eprintln!("skipped: set WASMKERNEL_TEST_SET");
        return;
    };
    let mut rig = Rig::shaped(Shape {
        set: Some(Path::new(&set)),
        idle_secs: 600,
        extra: Some("warm_profiles = [\"minimal\"]\n"),
        ..Shape::default()
    });
    let bases = rig.pod_dir.join("shared/bases/v1/base");
    assert!(within(Duration::from_secs(300), || tree(&bases).len() == 4));
    assert!(within(Duration::from_secs(30), || builders(&rig).is_empty()));
    assert_eq!(rig.pod.sup.builds(), 1);
    let stamp = |name: &str| fs::metadata(bases.join(name)).unwrap().modified().unwrap();
    let files = tree(&bases);
    let before: Vec<_> = files.iter().map(|f| stamp(f)).collect();
    // A create of that profile builds nothing more.
    let svc = rig.router();
    svc.create(&rig.account("test-a"), named("t")).unwrap();
    assert_eq!(rig.pod.sup.builds(), 1);

    // The next supervisor's warm builder finds the base installed: it builds and copies nothing.
    rig.restart_pod();
    assert!(within(Duration::from_secs(60), || builders(&rig).is_empty()));
    assert_eq!(rig.pod.sup.builds(), 0);
    assert_eq!(tree(&bases), files);
    assert_eq!(files.iter().map(|f| stamp(f)).collect::<Vec<_>>(), before);
    no_build_left(&rig);
}
