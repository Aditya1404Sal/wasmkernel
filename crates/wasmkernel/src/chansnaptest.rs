// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The guest channel across a snapshot on the real kernels: old sessions end and new ones work,
//! a host file system and a file open on it survive, and a detachable session attaches again.

use std::fs;
use std::io::{Read, Write};
use std::net::Shutdown;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::thread;
use std::time::{Duration, Instant};

use crate::api::{AttachOptions, Command, ConnectOptions, Machine, PtyOptions, StreamReader};
use crate::console::Exit;
use crate::fetch::FetchRequest;
use crate::hostdir::HostDir;
use crate::machine::{Initrd, Options};
use crate::mounts::{MountOptions, MountSpec};
use crate::restoretest::{LIMIT, Started, real, start, type_until, var};
use crate::snapshot::{Snapshot, SnapshotError, SnapshotOptions};
use crate::testdir::TempDir;
use crate::tty::{End, SessionCode};
use crate::vsock::Vsock;

const SEC: Duration = Duration::from_secs(1);

fn stop_opts() -> SnapshotOptions {
    SnapshotOptions {
        stop: true,
        ..SnapshotOptions::default()
    }
}

/// A stop snapshot, tried again while packets are on the way (Node's tests do the same).
fn quiet_stop(s: &Started) -> Arc<Snapshot> {
    for tries in 0.. {
        match s.m.snapshot(stop_opts()) {
            Ok(snap) => return snap,
            Err(SnapshotError::Busy(t)) if t.contains("in flight") && tries < 40 => {
                thread::sleep(Duration::from_millis(50));
            }
            Err(e) => panic!("{e:?} {}", s.log.text()),
        }
    }
    unreachable!()
}

/// Waits for kwtty (and the machine's own mounts, which exec waits for).
fn up(m: &Machine) {
    let r = m.exec(&Command::new("true").open_timeout(LIMIT));
    assert_eq!(r.map(|o| o.status), Ok(End::Exited(0)), "kwtty answers");
}

fn sh(m: &Machine, script: &str) -> String {
    let o = m
        .exec(&Command::new("sh").args(["-c", script]))
        .unwrap_or_else(|e| panic!("{script}: {e:?}"));
    String::from_utf8_lossy(&o.stdout).into_owned()
}

fn end(s: &Started) {
    s.m.stop(Exit {
        code: 124,
        reason: "test".into(),
    });
}

/// Reads `r` until what came holds `want`, for up to `limit`; what came, as text.
fn read_until(r: &mut StreamReader, want: &str, limit: Duration) -> String {
    let t = Instant::now();
    let mut got = Vec::new();
    let mut buf = [0u8; 4_096];
    loop {
        let text = String::from_utf8_lossy(&got).into_owned();
        if text.contains(want) {
            return text;
        }
        let left = limit.saturating_sub(t.elapsed());
        assert!(!left.is_zero(), "{want} not within {limit:?}: {text:?}");
        r.set_timeout(Some(left));
        match r.read(&mut buf) {
            Ok(0) => panic!("the output ended before {want}: {text:?}"),
            Ok(n) => got.extend_from_slice(&buf[..n]),
            Err(e) => panic!("{want}: {e}: {text:?}"),
        }
    }
}

/// A guest server started with `nc`, answering once it listens.
fn serve(m: &Machine, args: &[&str]) -> crate::api::Process {
    let nc = Command::new("nc")
        .args(args.iter().copied())
        .discard_stdout()
        .discard_stderr();
    m.spawn(&nc).expect("nc starts")
}

/// The UP bundle at one CPU, or the SMP kernel at `cpus` with the clone's base image.
fn kernel_at(cpus: u32) -> Option<(PathBuf, Initrd)> {
    let up = var("UNKERNEL_TEST_KERNEL")?;
    if cpus == 1 {
        return Some((up, Initrd::Bundled));
    }
    let smp = var("UNKERNEL_TEST_SMP_KERNEL")?;
    let base = up.parent()?.parent()?.join("initramfs").join("base.cpio");
    Some((smp, Initrd::File(base)))
}

fn machine_at(
    k: &(PathBuf, Initrd),
    cpus: u32,
    dir: &TempDir,
    restore: Option<Arc<Snapshot>>,
) -> Options {
    Options {
        initrd: k.1.clone(),
        cpus,
        ..real(&k.0, dir, restore)
    }
}

/// Node's api.test.ts:2532 at `cpus`: a program on pipes and its session do not outlive the
/// restore, and exec, connect and fetch work on the restored machine.
fn old_sessions_end_and_new_ones_work(cpus: u32) {
    let Some(k) = kernel_at(cpus) else { return };
    let dir = TempDir::new();
    let s = start(machine_at(&k, cpus, &dir, None));
    up(&s.m);
    let mut cat = s.m.spawn(&Command::new("cat")).expect("cat runs");
    let stdin = cat.stdin.take();
    let snap = quiet_stop(&s);
    assert_eq!(snap.cpus(), cpus);
    let old = cat.wait();
    assert!(!matches!(old, Ok(End::Exited(_))), "{old:?}");
    drop(stdin);

    let s2 = start(machine_at(&k, 0, &dir, Some(snap)));
    // The kernel reset the old session's connection, so kwtty hung its cat up.
    let t = Instant::now();
    while !sh(&s2.m, "pgrep -x cat; true").trim().is_empty() {
        assert!(t.elapsed() < 30 * SEC, "cat still runs after the restore");
        thread::sleep(Duration::from_millis(200));
    }
    assert_eq!(sh(&s2.m, "echo new"), "new\n");

    let _echo = serve(
        &s2.m,
        &["-lk", "-s", "127.0.0.1", "-p", "7000", "-e", "cat"],
    );
    let opts = ConnectOptions::default();
    let mut refused = 0;
    let c = loop {
        match s2.m.connect(7000, &opts) {
            Err(e) if e.code == SessionCode::Econnrefused && refused < 100 => {
                refused += 1;
                thread::sleep(Duration::from_millis(100));
            }
            other => break other.expect("connected to the guest's nc"),
        }
    };
    (&c).write_all(b"after the restore\n").unwrap();
    c.shutdown(Shutdown::Write).unwrap();
    let mut got = Vec::new();
    (&c).read_to_end(&mut got).expect("the echo ends with EOF");
    assert_eq!(got, b"after the restore\n");

    let http = "printf 'HTTP/1.0 200 OK\\r\\n\\r\\nguest-ok'";
    let _web = serve(
        &s2.m,
        &[
            "-lk",
            "-s",
            "127.0.0.1",
            "-p",
            "8001",
            "-e",
            "sh",
            "-c",
            http,
        ],
    );
    let mut tries = 0;
    let res = loop {
        match s2.m.fetch(&FetchRequest::get("http://guest:8001/")) {
            Err(_) if tries < 100 => {
                tries += 1;
                thread::sleep(Duration::from_millis(100));
            }
            other => break other.expect("fetched from the guest"),
        }
    };
    assert_eq!(res.status, 200);
    assert_eq!(res.bytes().unwrap(), b"guest-ok");
    end(&s2);
}

#[test]
fn old_sessions_end_and_new_ones_work_after_a_restore() {
    old_sessions_end_and_new_ones_work(1);
}

#[test]
fn old_sessions_end_and_new_ones_work_after_a_restore_at_2_cpus() {
    old_sessions_end_and_new_ones_work(2);
}

fn host_mount(path: &str, dir: &Path, read_only: bool) -> MountSpec {
    MountSpec {
        path: path.to_string(),
        fs: Arc::new(HostDir::new(dir).expect("the shared folder")),
        opts: MountOptions {
            read_only,
            ..MountOptions::default()
        },
    }
}

/// The real kernel with `mounts` as the machine's own.
fn with_mounts(
    k: &Path,
    dir: &TempDir,
    restore: Option<Arc<Snapshot>>,
    mounts: Vec<MountSpec>,
) -> Options {
    Options {
        vsock: Some(Vsock {
            mounts,
            ..Vsock::cli()
        }),
        ..real(k, dir, restore)
    }
}

/// The saved mounts' paths.
fn saved_paths(snap: &Snapshot) -> Vec<String> {
    let v = snap.devices.0.get("vsock").and_then(|v| v.get("mounts"));
    let list = v.and_then(|m| m.get("mounts")).and_then(|m| m.as_array());
    list.into_iter()
        .flatten()
        .filter_map(|m| m.get("path")?.as_str().map(str::to_string))
        .collect()
}

/// Node's api.test.ts:2718: a file open across the snapshot reads on at its offset; one
/// deleted on the host meanwhile answers ESTALE. With `UNKERNEL_TEST_MOUNT_OUT` (a folder with
/// an empty `share` in it) the folder shared is that one and the snapshot is written there too,
/// for Node to restore (tools/task10/node-restores-ours.sh).
#[test]
fn a_mount_and_an_open_file_survive_a_restore() {
    let Some(k) = var("UNKERNEL_TEST_KERNEL") else {
        return;
    };
    let (dir, tmp) = (TempDir::new(), TempDir::new());
    let out = std::env::var_os("UNKERNEL_TEST_MOUNT_OUT").map(PathBuf::from);
    let shared = out.as_ref().map_or(tmp.0.clone(), |o| o.join("share"));
    fs::write(shared.join("a"), "line1\nline2\n").unwrap();
    fs::write(shared.join("b"), "soon gone\n").unwrap();
    let s = start(with_mounts(
        &k,
        &dir,
        None,
        vec![host_mount("/mnt/h", &shared, false)],
    ));
    up(&s.m);
    let open = "exec 3< /mnt/h/a 4< /mnt/h/b; read -u 3 x; echo first-$x-$((2+3))\n";
    type_until(&s.ctl, &s.out, open, "first-line1-5", LIMIT);
    let snap = quiet_stop(&s);
    assert_eq!(saved_paths(&snap), ["/mnt/h"]);
    if let Some(o) = &out {
        snap.write_file(&o.join("rust-mount.kwsnap")).unwrap();
    }
    fs::remove_file(shared.join("b")).unwrap();

    let s2 = start(with_mounts(
        &k,
        &dir,
        Some(snap),
        vec![host_mount("/mnt/h", &shared, false)],
    ));
    let mounts = s2.m.mounts();
    let paths: Vec<&str> = mounts.iter().map(|m| m.path()).collect();
    assert_eq!(paths, ["/mnt/h"]);
    assert!(mounts[0].mounted());
    let next = "read -u 3 y; echo second-$y-$((3+4))\n";
    type_until(&s2.ctl, &s2.out, next, "second-line2-7", LIMIT);
    type_until(
        &s2.ctl,
        &s2.out,
        "cat <&4; echo cat-$?-$((4+5))\n",
        "cat-1-9",
        LIMIT,
    );
    let text = s2.out.text();
    assert!(text.contains("Stale file handle"), "{text:?}");
    // The mount serves new requests too.
    let r = sh(&s2.m, "echo new > /mnt/h/new.txt && cat /mnt/h/a");
    assert_eq!(r, "line1\nline2\n");
    assert_eq!(fs::read_to_string(shared.join("new.txt")).unwrap(), "new\n");
    end(&s2);
}

/// Node's mounts texts: a saved mount must be given, read-only as it was.
#[test]
fn a_restore_without_the_mount_is_refused() {
    let Some(k) = var("UNKERNEL_TEST_KERNEL") else {
        return;
    };
    let (dir, shared) = (TempDir::new(), TempDir::new());
    let s = start(with_mounts(
        &k,
        &dir,
        None,
        vec![host_mount("/mnt/h", &shared.0, false)],
    ));
    up(&s.m);
    let snap = quiet_stop(&s);
    let refused = |mounts: Vec<MountSpec>| {
        let opts = with_mounts(&k, &dir, Some(snap.clone()), mounts);
        let l = crate::machine::tests::lookup(&opts);
        let ctl = crate::console::Control::new();
        let out = crate::machine::tests::Sink::default();
        let (o, g) = (Box::new(out.clone()), Box::new(out.clone()));
        match Machine::start_in(opts, l, ctl, o, g) {
            Ok(_) => panic!("the restore started"),
            Err(e) => {
                assert_eq!(e.kind, crate::api::StartErrorKind::RestoreRefused);
                (e.exit.code, e.exit.reason)
            }
        }
    };
    let not_given = "snapshot: the snapshot has a host file system at /mnt/h, which this machine is not given (mounts)";
    assert_eq!(refused(Vec::new()), (1, not_given.to_string()));
    let ro = "snapshot: the host file system at /mnt/h is not read-only in the snapshot";
    let given = vec![host_mount("/mnt/h", &shared.0, true)];
    assert_eq!(refused(given), (1, ro.to_string()));
}

/// Node's api.test.ts:2854 (upstream 7cd65ac): restored with the mount served from another
/// folder, the mount's root and a shell's working directory there work.
#[test]
fn a_mount_restored_onto_another_folder_keeps_its_root() {
    let Some(k) = var("UNKERNEL_TEST_KERNEL") else {
        return;
    };
    let (dir, tmp) = (TempDir::new(), TempDir::new());
    let (a, b) = (tmp.0.join("a"), tmp.0.join("b"));
    for (d, f) in [(&a, "a.txt"), (&b, "b.txt")] {
        fs::create_dir(d).unwrap();
        fs::write(d.join(f), "").unwrap();
    }
    let mount = |at: &Path| vec![host_mount("/mnt/h", at, false)];
    let s = start(with_mounts(&k, &dir, None, mount(&a)));
    up(&s.m);
    assert_eq!(sh(&s.m, "ls /mnt/h"), "a.txt\n");
    type_until(&s.ctl, &s.out, "echo ready-$((1+2))\n", "ready-3", LIMIT);
    // The shell's working directory is the mount's root across the snapshot.
    let wait = "cd /mnt/h && while [ ! -e /tmp/go ]; do usleep 20000; done; ls >/tmp/cwd.out 2>&1; echo done >/tmp/done\n";
    s.ctl.push_input(wait.as_bytes());
    thread::sleep(Duration::from_millis(300));
    let snap = quiet_stop(&s);
    let s2 = start(with_mounts(&k, &dir, Some(snap), mount(&b)));
    // Past the guest's 1 s attribute cache.
    thread::sleep(Duration::from_millis(1_200));
    let script = "ls /mnt/h 2>&1 && cd /mnt/h 2>&1 && echo new > n.txt 2>&1 && ls 2>&1";
    assert_eq!(sh(&s2.m, script), "b.txt\nb.txt\nn.txt\n");
    assert_eq!(fs::read_to_string(b.join("n.txt")).unwrap(), "new\n");
    sh(&s2.m, "touch /tmp/go");
    let t = Instant::now();
    while !sh(&s2.m, "cat /tmp/done 2>/dev/null; true").contains("done") {
        assert!(t.elapsed() < 30 * SEC, "the shell did not finish");
        thread::sleep(Duration::from_millis(50));
    }
    assert_eq!(sh(&s2.m, "cat /tmp/cwd.out"), "b.txt\nn.txt\n");
    end(&s2);
}

/// Node's api.test.ts:2600 in short: a detachable session is in the snapshot's ttys, and after
/// the restore `attach` reaches the same shell, its screen replayed first.
#[test]
fn a_detachable_session_is_listed_and_attaches_after_a_restore() {
    let Some(k) = var("UNKERNEL_TEST_KERNEL") else {
        return;
    };
    let dir = TempDir::new();
    let s = start(real(&k, &dir, None));
    up(&s.m);
    let detachable = PtyOptions {
        detachable: true,
        ..PtyOptions::default()
    };
    let mut p =
        s.m.spawn_pty(&Command::shell(), &detachable)
            .expect("a pty");
    let id = p.session_id().expect("the guest has DETACH").to_string();
    let w = p.writer.as_mut().unwrap();
    w.write_all(b"PS1='ps1-mark> '; echo ready-$((6*7))\n")
        .unwrap();
    read_until(
        p.reader.as_mut().unwrap(),
        "ready-42\r\nps1-mark> ",
        30 * SEC,
    );
    let snap = quiet_stop(&s);
    let listed: Vec<_> = snap
        .ttys()
        .iter()
        .map(|t| (t.id.clone(), t.pid, t.pts, t.cols, t.rows))
        .collect();
    assert_eq!(listed, [(id.clone(), p.pid(), p.pts(), 80, 24)]);
    assert_eq!(
        p.wait(),
        Ok(End::Lost),
        "the old host's pty ends with its kernel"
    );

    let s2 = start(real(&k, &dir, Some(snap)));
    let mut q =
        s2.m.attach(&id, &AttachOptions::default())
            .expect("attached");
    assert_eq!((q.pid(), q.pts()), (p.pid(), p.pts()));
    // The replay, before anything is written: the screen with its prompt.
    read_until(q.reader.as_mut().unwrap(), "ps1-mark> ", 30 * SEC);
    let w = q.writer.as_mut().unwrap();
    w.write_all(b"echo again-$((5+5))-$$\n").unwrap();
    let again = format!("again-10-{}", p.pid());
    read_until(q.reader.as_mut().unwrap(), &again, 30 * SEC);
    end(&s2);
}

/// Node's file (tools/task10/node-mount-save.sh): its folder read-only at /mnt/h, fd 3 after
/// line 1 of `a` and fd 4 on `b`, unread. The folder is never written.
#[test]
fn restores_nodes_up_mount_file() {
    let (Some(k), Some(set)) = (
        var("UNKERNEL_TEST_KERNEL"),
        var("UNKERNEL_TEST_NODE_SNAPSHOTS"),
    ) else {
        return;
    };
    // The fixture's saved file handles name macOS inodes; elsewhere Node too answers ESTALE.
    if !cfg!(target_os = "macos") {
        println!("skipped: up-mount.kwsnap was made on macOS");
        return;
    }
    let snap = Snapshot::read_file(&set.join("up-mount.kwsnap")).unwrap();
    let dir = TempDir::new();
    let given = vec![host_mount("/mnt/h", &set.join("up-mount"), true)];
    let s = start(with_mounts(&k, &dir, Some(Arc::new(snap)), given));
    let next = "read -u 3 y; echo second-$y-$((3+4))\n";
    type_until(&s.ctl, &s.out, next, "second-line2-7", LIMIT);
    type_until(
        &s.ctl,
        &s.out,
        "cat <&4; echo cat-$?-$((4+5))\n",
        "cat-0-9",
        LIMIT,
    );
    assert!(
        s.out.text().contains("not read before"),
        "{:?}",
        s.out.text()
    );
    assert_eq!(sh(&s.m, "cat /mnt/h/a"), "line1\nline2\n");
    end(&s);
}
