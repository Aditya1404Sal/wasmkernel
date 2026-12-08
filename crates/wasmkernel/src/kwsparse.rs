// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! kwsparse, the sparse image of the data disk template (`js/core/kwsparse.ts`), and making a
//! disk image file from one.

use std::fs::File;
use std::io::{self, Read};
use std::os::unix::fs::FileExt;
use std::path::Path;

use flate2::read::GzDecoder;

use crate::tmpfile::Temp;

const MAGIC: &[u8] = b"KWSPARS1";
const HEADER: usize = 24;
/// The most a gzipped image may unpack to.
const MAX_UNPACKED: u64 = 256 << 20;

/// A decoded image: disk block `indices[i]` holds `block(i)`; every other block is zeros.
pub(crate) struct Kwsparse {
    pub size: u64,
    pub block_size: u32,
    pub indices: Vec<u64>,
    /// The stored blocks, back to back.
    data: Vec<u8>,
}

impl Kwsparse {
    pub(crate) fn block(&self, i: usize) -> &[u8] {
        let bs = self.block_size as usize;
        &self.data[i * bs..(i + 1) * bs]
    }
}

/// An image that is not gzipped, every field checked before it is used (`decodeKwsparse`).
pub(crate) fn decode(bytes: &[u8]) -> Result<Kwsparse, String> {
    if bytes.len() < HEADER {
        return Err(format!(
            "kwsparse: truncated header ({} bytes)",
            bytes.len()
        ));
    }
    if &bytes[..8] != MAGIC {
        return Err("kwsparse: not a kwsparse image (bad magic)".into());
    }
    let u64_at = |at: usize| u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap());
    let u32_at = |at: usize| u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap());
    let (size, block_size, n) = (u64_at(8), u32_at(16), u32_at(20));
    if !block_size.is_power_of_two() || block_size < 512 {
        return Err(format!("kwsparse: bad block size {block_size}"));
    }
    // HEADER + 8 N + N block_size.
    let expected = u64::from(n)
        .checked_mul(8 + u64::from(block_size))
        .and_then(|b| b.checked_add(HEADER as u64))
        .unwrap_or(u64::MAX);
    if bytes.len() as u64 != expected {
        return Err(format!(
            "kwsparse: {} bytes, expected {expected} for {n} blocks",
            bytes.len()
        ));
    }
    let mut indices: Vec<u64> = Vec::with_capacity(n as usize);
    for i in 0..n as usize {
        let b = u64_at(HEADER + 8 * i);
        if indices.last().is_some_and(|&prev| b <= prev) {
            return Err(format!("kwsparse: unsorted block index {b}"));
        }
        let end = b
            .checked_add(1)
            .and_then(|e| e.checked_mul(u64::from(block_size)));
        if end.is_none_or(|end| end > size) {
            return Err(format!(
                "kwsparse: block index {b} is outside the disk of {size} bytes"
            ));
        }
        indices.push(b);
    }
    Ok(Kwsparse {
        size,
        block_size,
        data: bytes[HEADER + 8 * indices.len()..].to_vec(),
        indices,
    })
}

/// `decode`, after a gunzip when the bytes start with gzip's 1f 8b.
pub(crate) fn read(bytes: &[u8]) -> Result<Kwsparse, String> {
    if bytes.starts_with(&[0x1f, 0x8b]) {
        decode(&gunzip(bytes, MAX_UNPACKED)?)
    } else {
        decode(bytes)
    }
}

/// The unpacked bytes, refused past `max`.
fn gunzip(bytes: &[u8], max: u64) -> Result<Vec<u8>, String> {
    let mut out = Vec::new();
    GzDecoder::new(bytes)
        .take(max + 1)
        .read_to_end(&mut out)
        .map_err(|e| format!("kwsparse: bad gzip data: {e}"))?;
    if out.len() as u64 > max {
        return Err(format!(
            "kwsparse: the gzip data unpacks to more than {max} bytes"
        ));
    }
    Ok(out)
}

/// Makes the image file `path` from `img`, sparse, never over a file that exists
/// (`createImageFromKwsparse`).
pub(crate) fn create_image(path: &Path, img: &Kwsparse) -> io::Result<()> {
    let mut tmp = Temp::new(path, ".tmp-", 0o666)?;
    write_image(tmp.file(), img)?;
    // The link fails if `path` exists, also when it appeared meanwhile.
    tmp.link(path)
}

fn write_image(f: &File, img: &Kwsparse) -> io::Result<()> {
    f.set_len(img.size)?;
    for (i, &b) in img.indices.iter().enumerate() {
        f.write_all_at(img.block(i), b * u64::from(img.block_size))?;
    }
    f.sync_all()
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::testdir::TempDir;
    use std::fs;
    use std::io::Write;
    use std::os::unix::fs::MetadataExt;

    /// An image of `size` bytes whose block `indices[i]` is filled with byte `i + 1`.
    pub(crate) fn img(size: u64, bs: u32, indices: &[u64]) -> Vec<u8> {
        let mut v = b"KWSPARS1".to_vec();
        v.extend_from_slice(&size.to_le_bytes());
        v.extend_from_slice(&bs.to_le_bytes());
        v.extend_from_slice(&(indices.len() as u32).to_le_bytes());
        for b in indices {
            v.extend_from_slice(&b.to_le_bytes());
        }
        for i in 0..indices.len() {
            v.extend(std::iter::repeat_n(i as u8 + 1, bs as usize));
        }
        v
    }

    pub(crate) fn gz(bytes: &[u8]) -> Vec<u8> {
        let mut e = flate2::write::GzEncoder::new(Vec::new(), flate2::Compression::default());
        e.write_all(bytes).unwrap();
        e.finish().unwrap()
    }

    /// The names in `dir` that hold ".tmp-".
    pub(crate) fn tmp_files(dir: &Path) -> Vec<String> {
        let names = fs::read_dir(dir).unwrap().map(|e| e.unwrap().file_name());
        let names = names.map(|n| n.to_string_lossy().into_owned());
        names.filter(|n| n.contains(".tmp-")).collect()
    }

    #[test]
    fn decodes_a_good_image() {
        let k = decode(&img(4 << 30, 4096, &[0, 5, 1048575])).unwrap();
        assert_eq!((k.size, k.block_size), (4 << 30, 4096));
        assert_eq!(k.indices, [0, 5, 1048575]);
        assert_eq!(k.block(2), [3; 4096]);
        assert_eq!(k.block(0)[0], 1);
    }

    #[test]
    fn refuses_each_bad_case() {
        let good = img(1 << 20, 4096, &[1, 2]);
        let mut bad_magic = good.clone();
        bad_magic[0] = b'X';
        let mut longer = good.clone();
        longer.push(0);
        let shorter = &good[..good.len() - 1];
        let mut cases: Vec<(&str, Vec<u8>)> = vec![
            ("magic", bad_magic),
            ("truncated", good[..23].to_vec()),
            ("expected", longer),
            ("expected", shorter.to_vec()),
            ("unsorted", img(1 << 20, 4096, &[5, 5])),
            ("unsorted", img(1 << 20, 4096, &[5, 3])),
            ("outside", img(1 << 20, 4096, &[(1 << 20) / 4096])),
            ("outside", img(u64::MAX - 10, 4096, &[1 << 60])),
        ];
        for bs in [0u32, 1000, 256] {
            let mut b = img(1 << 20, 4096, &[1]);
            b[16..20].copy_from_slice(&bs.to_le_bytes());
            cases.push(("block size", b));
        }
        // 2^32 - 1 blocks of 2 GiB: refused by the length, before anything is allocated.
        let mut huge = img(1 << 20, 4096, &[]);
        huge[16..24].copy_from_slice(&[0, 0, 0, 0x80, 0xff, 0xff, 0xff, 0xff]);
        cases.push(("expected", huge));
        for (word, bytes) in cases {
            match decode(&bytes) {
                Err(e) => assert!(
                    e.starts_with("kwsparse: ") && e.contains(word),
                    "{word}: {e}"
                ),
                Ok(_) => panic!("{word}: decoded"),
            }
        }
    }

    #[test]
    fn gzip_is_detected() {
        let plain = img(1 << 20, 4096, &[0, 7]);
        let (a, b) = (read(&gz(&plain)).unwrap(), decode(&plain).unwrap());
        assert_eq!(
            (a.size, a.block_size, &a.indices),
            (b.size, b.block_size, &b.indices)
        );
        assert_eq!((a.block(0), a.block(1)), (b.block(0), b.block(1)));
        assert_eq!(read(&plain).unwrap().indices, [0, 7]);
        let e = read(&gz(&plain)[..20]).err().unwrap();
        assert!(e.starts_with("kwsparse: "), "{e}");
        assert_eq!(gunzip(&gz(&[7; 1000]), 1000), Ok(vec![7; 1000]));
        let e = gunzip(&gz(&[7; 1001]), 1000).unwrap_err();
        assert_eq!(e, "kwsparse: the gzip data unpacks to more than 1000 bytes");
    }

    #[test]
    fn create_image_is_sparse_and_exact() {
        let dir = TempDir::new();
        let p = dir.0.join("d.img");
        let k = decode(&img(4 << 30, 4096, &[0, 5, 1048575])).unwrap();
        create_image(&p, &k).unwrap();
        let m = fs::metadata(&p).unwrap();
        assert_eq!(m.len(), 4294967296);
        assert!(m.blocks() * 512 < 16 << 20, "{} blocks", m.blocks());
        let f = fs::File::open(&p).unwrap();
        let at = |off: u64| {
            let mut b = vec![0xee; 4096];
            std::os::unix::fs::FileExt::read_exact_at(&f, &mut b, off).unwrap();
            b
        };
        assert_eq!(at(0), [1; 4096]);
        assert_eq!(at(5 * 4096), [2; 4096]);
        assert_eq!(at(1048575 * 4096), [3; 4096]);
        assert_eq!(at(8192), [0; 4096]);
        assert!(tmp_files(&dir.0).is_empty());
    }

    #[test]
    fn create_image_never_replaces_a_file() {
        let dir = TempDir::new();
        let p = dir.0.join("d.img");
        fs::write(&p, "keep").unwrap();
        let k = decode(&img(1 << 20, 4096, &[1])).unwrap();
        let e = create_image(&p, &k).unwrap_err();
        assert_eq!(e.kind(), io::ErrorKind::AlreadyExists, "{e}");
        assert_eq!(fs::read_to_string(&p).unwrap(), "keep");
        assert!(tmp_files(&dir.0).is_empty());
    }

    #[test]
    fn a_leftover_temporary_does_not_block_the_next_create() {
        // A host killed while it made d.img, with this pid: a container's host is pid 1 each time.
        let dir = TempDir::new();
        let p = dir.0.join("d.img");
        fs::write(
            dir.0
                .join(format!("d.img.tmp-{}-fedcba9876543210", std::process::id())),
            "old",
        )
        .unwrap();
        // One that a host still writes stays.
        let held = dir.0.join("d.img.tmp-1-0123456789abcdef");
        fs::write(&held, "held").unwrap();
        let lock = crate::testdir::locked(&held);
        let k = decode(&img(1 << 20, 4096, &[1])).unwrap();
        create_image(&p, &k).unwrap();
        assert_eq!(fs::metadata(&p).unwrap().len(), 1 << 20);
        assert_eq!(tmp_files(&dir.0), ["d.img.tmp-1-0123456789abcdef"]);
        drop(lock);
    }

    #[test]
    fn a_failed_create_leaves_no_temporary_file() {
        // A length no file can have: set_len fails after the temporary file exists.
        let dir = TempDir::new();
        let p = dir.0.join("d.img");
        let k = decode(&img(u64::MAX - 10, 4096, &[])).unwrap();
        assert!(create_image(&p, &k).is_err());
        assert!(!p.exists() && tmp_files(&dir.0).is_empty());
    }
}
