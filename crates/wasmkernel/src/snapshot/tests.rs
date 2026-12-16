// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

use serde_json::json;

use super::*;
use crate::testdir::{NoWrites, TempDir};

const UP: &[u8] = include_bytes!("fixtures/tiny-up.kwsnap");
const SMP: &[u8] = include_bytes!("fixtures/tiny-smp.kwsnap");

fn failed(r: Result<Snapshot, SnapshotError>) -> String {
    match r {
        Err(SnapshotError::Failed(t)) => t,
        Err(e) => panic!("{e:?}"),
        Ok(_) => panic!("decoded"),
    }
}

/// A file of `header` and `tail`, with the header length filled in.
fn file(header: &str, tail: &[u8]) -> Vec<u8> {
    let mut v = b"KWSNAP1\n".to_vec();
    v.extend((header.len() as u32).to_le_bytes());
    v.extend(header.as_bytes());
    v.extend(tail);
    v
}

fn header(extra: &str) -> String {
    format!("{{\"version\":1,\"memoryBytes\":131072,\"inputBytes\":0,\"chunks\":0{extra}}}")
}

fn disk(name: &str, id: &str, generation: u64, stamp: Option<&str>) -> DiskState {
    DiskState {
        name: name.into(),
        identity: id.into(),
        generation,
        stamp: stamp.map(Into::into),
    }
}

#[test]
fn decodes_nodes_tiny_up_file() {
    let s = Snapshot::decode(UP).unwrap();
    assert_eq!(s.cpus(), 1);
    assert_eq!(s.memory_bytes(), 262144);
    assert_eq!(s.memory.chunks, [1, 3]);
    assert_eq!(s.memory.data[300], (300 % 251) as u8);
    assert_eq!(s.input, b"ab");
    assert_eq!(s.monotonic_ms, 1234.5);
    assert_eq!(s.free_bytes(), 65536);
    assert_eq!(s.devices.0["vsock"]["guestCid"], 3);
    assert!(s.ttys().is_empty());
}

#[test]
fn decodes_nodes_tiny_smp_file() {
    let s = Snapshot::decode(SMP).unwrap();
    assert_eq!(s.cpus(), 2);
    assert_eq!(s.ttys().len(), 1);
    assert_eq!(s.ttys()[0].id, "abc");
    assert_eq!(s.disks()[0].generation, 3);
    assert_eq!(
        s.disks()[0].stamp.as_deref(),
        Some("size=1048576 mtime=1700000000000000000")
    );
    assert!(s.devices.0["vsock"].is_null());
    assert_eq!(s.devices.0["display"]["x"], 1);
}

#[test]
fn a_round_trip_keeps_every_field_and_unknown_keys() {
    for bytes in [UP, SMP] {
        let mut a = Snapshot::decode(bytes).unwrap();
        a.devices
            .0
            .insert("future".into(), json!({"k": [1, 2], "z": null}));
        let out = a.encode();
        let text = String::from_utf8_lossy(&out[12..80]).to_string();
        assert!(
            text.starts_with("{\"version\":1,\"fingerprint\":"),
            "{text}"
        );
        let b = Snapshot::decode(&out).unwrap();
        assert_eq!(a.fingerprint, b.fingerprint);
        assert_eq!(a.cpus, b.cpus);
        assert_eq!(a.free_bytes, b.free_bytes);
        assert_eq!(a.monotonic_ms, b.monotonic_ms);
        assert_eq!(a.console_size, b.console_size);
        assert_eq!(a.input, b.input);
        assert_eq!(a.disks, b.disks);
        assert_eq!(a.devices, b.devices);
        assert_eq!(a.ttys, b.ttys);
        assert_eq!(a.memory, b.memory);
    }
}

#[test]
fn encode_writes_only_non_zero_chunks_ascending() {
    let mut s = Snapshot::decode(UP).unwrap();
    let mut data = vec![7u8; CHUNK];
    data.extend(vec![0u8; CHUNK]);
    data.extend(vec![9u8; CHUNK]);
    s.memory = MemImage {
        memory_bytes: 262144,
        chunks: vec![3, 2, 1],
        data,
    };
    // chunk 3 holds 7s, chunk 2 is all zero, chunk 1 holds 9s.
    let out = s.encode();
    assert_eq!(s.encoded_len(), out.len() as u64);
    let d = Snapshot::decode(&out).unwrap();
    assert_eq!(d.memory.chunks, [1, 3]);
    assert_eq!(d.memory.data[0], 9);
    assert_eq!(d.memory.data[CHUNK], 7);
    let mut w = Vec::new();
    assert_eq!(s.write_to(&mut w).unwrap(), out.len() as u64);
    assert_eq!(w, out);
}

#[test]
fn refusals_have_their_texts() {
    assert_eq!(
        failed(Snapshot::decode(b"nope")),
        "not an unkernel snapshot"
    );
    assert_eq!(failed(Snapshot::decode(b"")), "not an unkernel snapshot");
    assert_eq!(
        failed(Snapshot::decode(b"KWSNAP1\n")),
        "snapshot: the file is cut short"
    );
    let mut long = b"KWSNAP1\n".to_vec();
    long.extend(1000u32.to_le_bytes());
    long.extend(b"{}");
    assert_eq!(
        failed(Snapshot::decode(&long)),
        "snapshot: the file is cut short"
    );
    assert_eq!(
        failed(Snapshot::decode(&file("{\"version\":2}", b""))),
        "unsupported snapshot version 2"
    );
    assert!(
        failed(Snapshot::decode(&file("not json", b"")))
            .starts_with("snapshot: the header is not JSON (")
    );
    assert_eq!(
        failed(Snapshot::decode(&file(
            &header(",\"memoryBytes\":100"),
            b""
        ))),
        "snapshot: memoryBytes 100 is not a multiple of 64 KiB"
    );
    assert_eq!(
        failed(Snapshot::decode(&file(
            &header(",\"memoryBytes\":4295032832"),
            b""
        ))),
        "snapshot: memoryBytes 4295032832 is above 4 GiB"
    );
    let mut rec = 5u32.to_le_bytes().to_vec();
    rec.extend(vec![1u8; CHUNK]);
    assert_eq!(
        failed(Snapshot::decode(&file(&header(",\"chunks\":1"), &rec))),
        "snapshot: chunk 5 is past the memory's end (2 chunks)"
    );
    assert_eq!(
        failed(Snapshot::decode(&file(
            &header(",\"chunks\":1"),
            &rec[..100]
        ))),
        "snapshot: the file is cut short"
    );
    assert_eq!(
        failed(Snapshot::decode(&file(&header(",\"memory64\":true"), b""))),
        "snapshot: a 64-bit memory; this host runs 32-bit kernels"
    );
}

#[test]
fn the_cpu_rule_follows_node() {
    for (extra, want) in [
        ("", 1),
        (",\"cpus\":0", 1),
        (",\"cpus\":1.5", 1),
        (",\"cpus\":\"2\"", 1),
        (",\"cpus\":3", 3),
    ] {
        let s = Snapshot::decode(&file(&header(extra), b"")).unwrap();
        assert_eq!(s.cpus(), want, "{extra}");
    }
    assert_eq!(cpu_mismatch(1, 1), None);
    assert_eq!(
        cpu_mismatch(1, 2).as_deref(),
        Some("the snapshot has 1 CPU, this machine has 2")
    );
    assert_eq!(
        cpu_mismatch(2, 1).as_deref(),
        Some("the snapshot has 2 CPUs, this machine has 1")
    );
    assert_eq!(cpu_mismatch(20, 16), None);
}

#[test]
fn disk_mismatch_texts_follow_node() {
    let a = disk("a.img", "ia", 1, Some("s1"));
    let b = disk("b.img", "ib", 2, None);
    let ok = |d: &DiskState| Ok(d.clone());
    assert_eq!(disk_mismatch(std::slice::from_ref(&a), &[ok(&a)]), None);
    assert_eq!(
        disk_mismatch(&[a.clone(), b.clone()], &[ok(&a)]).as_deref(),
        Some("disk wdb (b.img) is missing: the snapshot has 2 disk(s), 1 given")
    );
    assert_eq!(
        disk_mismatch(std::slice::from_ref(&a), &[ok(&a), ok(&b)]).as_deref(),
        Some("disk wdb was not in the snapshot: it has 1 disk(s), 2 given")
    );
    let other = disk("c.img", "ic", 1, Some("s1"));
    assert_eq!(
        disk_mismatch(std::slice::from_ref(&a), &[ok(&other)]).as_deref(),
        Some("disk wda (c.img) is not the disk of the snapshot (a.img)")
    );
    let newer = DiskState {
        generation: 4,
        ..a.clone()
    };
    assert_eq!(
        disk_mismatch(std::slice::from_ref(&a), &[ok(&newer)]).as_deref(),
        Some("disk wda (a.img) was written after the snapshot (generation 4, the snapshot has 1)")
    );
    let stamped = DiskState {
        stamp: None,
        ..a.clone()
    };
    assert_eq!(
        disk_mismatch(std::slice::from_ref(&a), &[ok(&stamped)]).as_deref(),
        Some("disk wda (a.img) was changed by another program after the snapshot (s1, now -)")
    );
    assert_eq!(
        disk_mismatch(std::slice::from_ref(&a), &[Err("why".into())]).as_deref(),
        Some("disk wda: why")
    );
}

#[test]
fn the_stamp_mismatch_texts_are_nodes() {
    let (a, b) = ("a".repeat(64), "b".repeat(64));
    let distro = |stamp: Option<&str>| disk("d.erofs", "distro erofs size=1", 0, stamp);
    let sha = |h: &str| distro(Some(&format!("sha256={h}")));
    let mismatch = |saved: DiskState, now: DiskState| disk_mismatch(&[saved], &[Ok(now)]).unwrap();
    assert_eq!(
        mismatch(sha(&a), sha(&b)),
        format!("disk wda (d.erofs) was given the SHA-256 {b}, the snapshot's image has {a}")
    );
    assert_eq!(
        mismatch(sha(&a), distro(Some("size=1 mtime=2"))),
        format!(
            "disk wda (d.erofs): the snapshot knows this image by its SHA-256 ({a}): give that as the distro's sha256"
        )
    );
    assert_eq!(
        mismatch(distro(Some("size=1 mtime=2")), sha(&b)),
        "disk wda (d.erofs) was given a SHA-256, but the snapshot knows this image by its source (size=1 mtime=2): restore without sha256"
    );
    assert_eq!(
        mismatch(distro(None), sha(&b)),
        "disk wda (d.erofs) was given a SHA-256, but the snapshot knows this image by its source (-): restore without sha256"
    );
    assert_eq!(
        mismatch(
            distro(Some("size=1 mtime=2")),
            distro(Some("size=1 mtime=3"))
        ),
        "disk wda (d.erofs) was changed by another program after the snapshot (size=1 mtime=2, now size=1 mtime=3), or it is the same image from another file or URL (a snapshot taken with the image's sha256 restores from any copy)"
    );
    // A disk that is not a distro image keeps the plain text.
    let plain = |stamp: &str| disk("d.img", "file", 0, Some(stamp));
    assert_eq!(
        mismatch(plain("s1"), plain("s2")),
        "disk wda (d.img) was changed by another program after the snapshot (s1, now s2)"
    );
}

#[test]
fn device_mismatch_texts_follow_node() {
    let none = Present {
        vsock: false,
        shm: false,
        network: false,
    };
    let vsock = Present {
        vsock: true,
        shm: false,
        network: false,
    };
    let mut saved = DeviceStates::default();
    assert_eq!(device_mismatch(&saved, &none, None), None);
    assert_eq!(
        device_mismatch(&saved, &vsock, None).as_deref(),
        Some("the snapshot has no vsock device, but this machine is given one")
    );
    saved.0.insert("vsock".into(), json!({"guestCid": 3}));
    assert_eq!(
        device_mismatch(&saved, &none, None).as_deref(),
        Some("the snapshot has a vsock device, which this machine is not given")
    );
    saved.0.insert("vsock".into(), Value::Null);
    assert_eq!(device_mismatch(&saved, &vsock, None), None);
    saved.0.insert("display".into(), json!({}));
    assert_eq!(
        device_mismatch(&saved, &vsock, None).as_deref(),
        Some("the snapshot has a display device, which this machine is not given")
    );
    saved.0.remove("display");
    let net = Present {
        vsock: true,
        network: true,
        shm: false,
    };
    saved
        .0
        .insert("network".into(), json!({"mac": [2, 0, 0, 0, 0, 1]}));
    assert_eq!(device_mismatch(&saved, &net, None), None);
    assert_eq!(
        device_mismatch(&saved, &net, Some([2, 0, 0, 0, 0, 1])),
        None
    );
    assert_eq!(
        device_mismatch(&saved, &net, Some([2, 0, 0, 0, 0, 9])).as_deref(),
        Some("the network device has another MAC than in the snapshot")
    );
}

/// A memory of `chunks` chunks whose every byte is `fill`.
fn filled(chunks: usize, fill: u8) -> Vec<u8> {
    vec![fill; chunks * CHUNK]
}

#[test]
fn copy_memory_leaves_out_free_pages() {
    let mut bytes = filled(4, 5);
    let mem = GuestMem::new(&mut bytes);
    let mut map = vec![0u8; 8];
    map[2] = 0xff; // chunk 1 holds pages 16..32: pages 16 to 23 here
    map[3] = 0x00;
    map[4] = 0xff; // chunk 2: pages 32..48, all
    map[5] = 0xff;
    // Chunk 1 is pages 16..32: bits of bytes 2 and 3. Chunk 2 is pages 32..48: bytes 4 and 5.
    let (img, free) = copy_memory(&mem, Some(&map), 64);
    assert_eq!(img.chunks, [0, 1, 3]);
    assert_eq!(free, 24 * 4096);
    let c1 = &img.data[CHUNK..2 * CHUNK];
    assert!(c1[..32768].iter().all(|&b| b == 0));
    assert!(c1[32768..].iter().all(|&b| b == 5));
    let (img, free) = copy_memory(&mem, Some(&map), 32);
    assert_eq!(img.chunks, [0, 1, 2, 3]);
    assert_eq!(free, 8 * 4096);
    let (img, free) = copy_memory(&mem, None, 0);
    assert_eq!((img.chunks.len(), free), (4, 0));
}

#[test]
fn restore_memory_zeroes_data_below_the_end_only() {
    let mut bytes = filled(4, 0);
    bytes[..CHUNK].fill(1);
    bytes[3 * CHUNK..].fill(2);
    let image = MemImage {
        memory_bytes: 4 * CHUNK as u64,
        chunks: vec![1],
        data: vec![8; CHUNK],
    };
    let mut mem = GuestMem::new(&mut bytes);
    restore_memory(&mut mem, &image, 131072).unwrap();
    assert!(bytes[..CHUNK].iter().all(|&b| b == 0));
    assert!(bytes[CHUNK..2 * CHUNK].iter().all(|&b| b == 8));
    assert!(bytes[3 * CHUNK..].iter().all(|&b| b == 2));
    let mut small = filled(2, 0);
    let mut mem = GuestMem::new(&mut small);
    assert!(restore_memory(&mut mem, &image, 0).is_err());
}

#[test]
fn write_file_replaces_atomically() {
    let dir = TempDir::new();
    let path = dir.0.join("a.kwsnap");
    std::fs::write(&path, b"old").unwrap();
    let s = Snapshot::decode(SMP).unwrap();
    let n = s.write_file(&path).unwrap();
    assert_eq!(std::fs::read(&path).unwrap(), s.encode());
    assert_eq!(n, s.encoded_len());
    assert_eq!(Snapshot::read_file(&path).unwrap().cpus, 2);
    assert!(Snapshot::read_file(&dir.0.join("none")).is_err());
    let sub = dir.0.join("ro");
    std::fs::create_dir(&sub).unwrap();
    if let Some(_lock) = NoWrites::new(&sub) {
        assert!(s.write_file(&sub.join("b.kwsnap")).is_err());
    }
    assert_eq!(std::fs::read_dir(&sub).unwrap().count(), 0);
    assert_eq!(std::fs::read_dir(&dir.0).unwrap().count(), 3); // cache, a.kwsnap, ro
}

#[test]
fn a_write_given_up_before_its_rename_leaves_the_file_as_it_was() {
    let dir = TempDir::new();
    let path = dir.0.join("a.kwsnap");
    std::fs::write(&path, b"old").unwrap();
    let token = crate::CancelToken::new();
    token.cancel();
    let s = Snapshot::decode(SMP).unwrap();
    let written = s.write_file_unless(&path, || token.is_cancelled());
    assert!(written.is_err(), "{written:?}");
    assert_eq!(std::fs::read(&path).unwrap(), b"old");
    assert_eq!(std::fs::read_dir(&dir.0).unwrap().count(), 2); // cache, a.kwsnap
}

#[test]
fn no_truncation_or_flip_of_a_fixture_panics() {
    let n = SMP.len();
    for len in (0..2048.min(n)).chain((2048..n).step_by(4096)) {
        let _ = Snapshot::decode(&SMP[..len]);
    }
    let mut v = SMP.to_vec();
    for i in 0..2048 {
        v[i] ^= 0xff;
        let _ = Snapshot::decode(&v);
        v[i] ^= 0xff;
    }
}

#[test]
fn nodes_real_files_round_trip() {
    let Some(dir) = std::env::var_os("UNKERNEL_TEST_NODE_SNAPSHOTS") else {
        eprintln!("skipped: set UNKERNEL_TEST_NODE_SNAPSHOTS");
        return;
    };
    for (name, cpus) in [("up-console.kwsnap", 1), ("smp2-console.kwsnap", 2)] {
        let bytes = std::fs::read(std::path::Path::new(&dir).join(name)).unwrap();
        let s = Snapshot::decode(&bytes).unwrap();
        assert_eq!((s.cpus(), s.memory_bytes()), (cpus, 512 << 20));
        let again = s.encode();
        assert_eq!(again.len(), bytes.len(), "{name}");
        assert_eq!(Snapshot::decode(&again).unwrap().memory, s.memory);
    }
}

#[cfg(feature = "zstd")]
mod zstd_files {
    use super::*;

    fn written(s: &Snapshot, dir: &TempDir) -> (std::path::PathBuf, u64) {
        let path = dir.0.join("z.kwsnap");
        let n = s.write_file_zstd(&path, 3).unwrap();
        (path, n)
    }

    #[test]
    fn a_zstd_file_reads_back_as_the_same_snapshot() {
        let dir = TempDir::new();
        for bytes in [UP, SMP] {
            let s = Snapshot::decode(bytes).unwrap();
            let (path, _) = written(&s, &dir);
            assert_eq!(Snapshot::read_file(&path).unwrap().encode(), s.encode());
        }
    }

    #[test]
    fn a_zstd_file_starts_with_the_magic_and_is_smaller() {
        let dir = TempDir::new();
        let s = Snapshot::decode(UP).unwrap();
        let (path, n) = written(&s, &dir);
        let raw = std::fs::read(&path).unwrap();
        assert_eq!(raw[..4], [0x28, 0xB5, 0x2F, 0xFD]);
        assert_eq!(n, raw.len() as u64);
        assert!(n < s.encoded_len(), "{n} vs {}", s.encoded_len());
    }

    #[test]
    fn a_cut_zstd_file_is_refused() {
        let dir = TempDir::new();
        let (path, _) = written(&Snapshot::decode(UP).unwrap(), &dir);
        let raw = std::fs::read(&path).unwrap();
        std::fs::write(&path, &raw[..raw.len() / 2]).unwrap();
        let t = failed(Snapshot::read_file(&path));
        assert!(t.contains("cannot read"), "{t}");
    }

    #[test]
    fn a_zstd_stream_past_the_cap_is_refused_as_too_big() {
        let path = std::path::Path::new("big.kwsnap");
        let packed = zstd::encode_all(&[7u8; 2000][..], 3).unwrap();
        let text = "snapshot: big.kwsnap decompresses to more than 1000 bytes";
        let over = file::unzstd_within(path, &packed, 1000).map(|b| b.len());
        assert_eq!(over, Err(SnapshotError::Failed(text.into())));
        let whole = file::unzstd_within(path, &packed, 2000).unwrap();
        assert_eq!(whole.len(), 2000);
    }

    #[test]
    fn a_zstd_write_leaves_only_the_file() {
        let dir = TempDir::new();
        written(&Snapshot::decode(SMP).unwrap(), &dir);
        assert_eq!(std::fs::read_dir(&dir.0).unwrap().count(), 2); // cache, z.kwsnap
    }

    #[test]
    fn a_real_snapshot_round_trips_through_zstd() {
        use crate::api::Command;
        use crate::restoretest::{LIMIT, real, start, type_until, var};
        use std::sync::Arc;
        let Some(k) = var("UNKERNEL_TEST_KERNEL") else {
            eprintln!("skipped: set UNKERNEL_TEST_KERNEL");
            return;
        };
        let dir = TempDir::new();
        let s = start(real(&k, &dir, None));
        type_until(&s.ctl, &s.out, "echo ready-$((6*7))\n", "ready-42", LIMIT);
        let stop = SnapshotOptions {
            stop: true,
            ..SnapshotOptions::default()
        };
        let snap = s.m.snapshot(stop).unwrap();
        assert_eq!(s.m.wait().reason, "stopped after a snapshot");
        let path = dir.0.join("real.kwsnap.zst");
        let n = snap.write_file_zstd(&path, 3).unwrap();
        eprintln!("raw {} zstd {n}", snap.encoded_len());
        assert!(n < snap.encoded_len() / 2);
        let back = Arc::new(Snapshot::read_file(&path).unwrap());
        let r = start(real(&k, &dir, Some(back)));
        let cmd = Command::new("echo").arg("ok");
        let out =
            r.m.exec(&cmd.open_timeout(std::time::Duration::from_secs(60)));
        assert_eq!(out.unwrap().stdout, b"ok\n", "{}", r.log.text());
    }
}

#[cfg(not(feature = "zstd"))]
#[test]
fn a_zstd_file_needs_the_feature() {
    let dir = TempDir::new();
    let path = dir.0.join("z.kwsnap");
    std::fs::write(&path, [0x28, 0xB5, 0x2F, 0xFD, 0, 0, 0, 0]).unwrap();
    let t = failed(Snapshot::read_file(&path));
    assert!(
        t.ends_with("a zstd-compressed snapshot needs the zstd feature"),
        "{t}"
    );
}

#[test]
fn read_file_still_reads_plain_files() {
    let dir = TempDir::new();
    let path = dir.0.join("p.kwsnap");
    let s = Snapshot::decode(SMP).unwrap();
    s.write_file(&path).unwrap();
    assert_eq!(Snapshot::read_file(&path).unwrap().encode(), s.encode());
}
