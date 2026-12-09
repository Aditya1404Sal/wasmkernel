// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Files in and out as bytes (§6.7).

mod common;

use std::sync::OnceLock;
use std::time::{Duration, Instant};

use common::{config, ps, slack, stdout, test_set};
use sha2::{Digest, Sha256};
use wasmkernel_sandbox::{Cmd, Error, Owner, OwnerSpec, Sandbox, Sandboxes, Who};

/// The file's cap, 2 MiB, for every test here.
const MAX_FILE: usize = 2 << 20;

/// One `Sandboxes` (one base) for the file; each test has an owner of its own.
fn sandbox(test: &str) -> Option<(Owner, Sandbox)> {
    static SHARED: OnceLock<Option<Sandboxes>> = OnceLock::new();
    let sbs = SHARED
        .get_or_init(|| {
            let mut c = config(&test_set()?);
            c.limits.max_sandboxes = 32;
            c.limits.max_file_bytes = MAX_FILE;
            Some(Sandboxes::new(c).unwrap())
        })
        .as_ref()?;
    let owner = sbs
        .owner(OwnerSpec {
            save_key: test.into(),
            labels: Vec::new(),
        })
        .unwrap();
    let sb = owner.open("a").unwrap();
    Some((owner, sb))
}

/// `len` bytes from a fixed xorshift seed.
fn noise(len: usize) -> Vec<u8> {
    let mut x = 0x9e37_79b9_7f4a_7c15_u64;
    (0..len)
        .map(|_| {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            (x >> 24) as u8
        })
        .collect()
}

fn sha(bytes: &[u8]) -> String {
    Sha256::digest(bytes)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect()
}

#[test]
fn binary_files_come_back_unchanged() {
    let Some((owner, sb)) = sandbox("binary") else {
        return;
    };
    let every: Vec<u8> = (0..=255u8).collect();
    for (path, data) in [("random.bin", noise(1 << 20)), ("bytes.bin", every)] {
        sb.write_file(path, &data, Who::User).unwrap();
        let back = sb.read_file(path, Who::User).unwrap();
        assert_eq!((back.len(), sha(&back)), (data.len(), sha(&data)), "{path}");
    }
    // The guest sees the same bytes.
    let sum = stdout(&sb, "sha256sum < random.bin");
    assert_eq!(
        sum.split_whitespace().next(),
        Some(sha(&noise(1 << 20)).as_str())
    );
    sb.write_file("empty", b"", Who::User).unwrap();
    assert_eq!(sb.read_file("empty", Who::User).unwrap(), b"");
    owner.close();
}

#[test]
fn a_relative_path_is_from_the_users_home() {
    let Some((owner, sb)) = sandbox("home") else {
        return;
    };
    sb.write_file("rel.txt", b"u", Who::User).unwrap();
    assert_eq!(stdout(&sb, "cat /home/user/rel.txt"), "u");
    sb.write_file("rel.txt", b"r", Who::Root).unwrap();
    assert_eq!(stdout(&sb, Cmd::new("cat /root/rel.txt").root()), "r");
    assert_eq!(sb.read_file("/home/user/rel.txt", Who::User).unwrap(), b"u");
    owner.close();
}

#[test]
fn a_file_written_as_root_belongs_to_root() {
    let Some((owner, sb)) = sandbox("root") else {
        return;
    };
    sb.write_file("/tmp/as-root", b"r", Who::Root).unwrap();
    sb.write_file("/tmp/as-user", b"u", Who::User).unwrap();
    assert_eq!(
        stdout(&sb, "stat -c '%U' /tmp/as-root /tmp/as-user"),
        "root\nuser\n"
    );
    // A root-only file: the user cannot read it, root can.
    sb.write_file("/root/secret", b"s", Who::Root).unwrap();
    let denied = sb.read_file("/root/secret", Who::User).unwrap_err();
    assert!(matches!(denied, Error::FileError(_)), "{denied:?}");
    assert_eq!(sb.read_file("/root/secret", Who::Root).unwrap(), b"s");
    owner.close();
}

#[test]
fn reading_a_missing_file_is_file_error() {
    let Some((owner, sb)) = sandbox("missing") else {
        return;
    };
    let Err(Error::FileError(text)) = sb.read_file("nope.txt", Who::User) else {
        panic!("not a file error");
    };
    assert!(text.contains("No such file"), "{text}");
    let Err(Error::FileError(text)) = sb.write_file("/no/dir/f", b"x", Who::User) else {
        panic!("not a file error");
    };
    assert!(text.contains("nonexistent directory"), "{text}");
    owner.close();
}

#[test]
fn reading_past_the_cap_is_file_too_large() {
    let Some((owner, sb)) = sandbox("read-cap") else {
        return;
    };
    stdout(
        &sb,
        "head -c 2097152 /dev/zero > at-cap; head -c 3145728 /dev/zero > big",
    );
    assert_eq!(sb.read_file("at-cap", Who::User).unwrap().len(), MAX_FILE);
    assert_eq!(
        sb.read_file("big", Who::User).unwrap_err(),
        Error::FileTooLarge
    );
    // An endless file ends at the cap, and its command is gone.
    let started = Instant::now();
    assert_eq!(
        sb.read_file("/dev/zero", Who::User).unwrap_err(),
        Error::FileTooLarge
    );
    let took = started.elapsed();
    assert!(took < slack(Duration::from_secs(20)), "{took:?}");
    let ps = ps(&sb);
    assert!(!ps.contains("cat"), "{ps}");
    owner.close();
}

#[test]
fn writing_past_the_cap_is_file_too_large() {
    let Some((owner, sb)) = sandbox("write-cap") else {
        return;
    };
    assert_eq!(
        sb.write_file("big", &vec![7; 3 << 20], Who::User)
            .unwrap_err(),
        Error::FileTooLarge
    );
    // It never ran: no file.
    assert_eq!(
        stdout(&sb, "ls big 2>&1 || true"),
        "ls: big: No such file or directory\n"
    );
    sb.write_file("ok", &vec![7; MAX_FILE], Who::User).unwrap();
    assert_eq!(stdout(&sb, "wc -c < ok"), "2097152\n");
    owner.close();
}

#[test]
fn hostile_paths_round_trip() {
    let Some((owner, sb)) = sandbox("hostile") else {
        return;
    };
    for (path, at) in [
        ("/tmp/a'b c$x", "/tmp/a'b c$x"),
        ("-x", "/home/user/-x"),
        ("/tmp/\"q\"", "/tmp/\"q\""),
    ] {
        let data = format!("bytes of {path}\n\0\u{1}").into_bytes();
        sb.write_file(path, &data, Who::User).unwrap();
        assert_eq!(sb.read_file(path, Who::User).unwrap(), data, "{path}");
        // The guest finds it at that exact path.
        let cmd = Cmd::new("cat -- \"$P\"").env("P", at);
        let out = sb.run(cmd, Default::default()).unwrap();
        assert_eq!(out.stdout, data, "{at}: {out:?}");
    }
    owner.close();
}
