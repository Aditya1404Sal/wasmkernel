// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Distro images: what file system a head holds, and where a distro NAME and the default
//! kernel are found: a source checkout, else the release, downloaded once into Node's cache.

use std::path::{Path, PathBuf};

use crate::machine::Distro;
use crate::release::{Lookup, Release, release, release_distro, release_kernel};

/// The default kernel of a source checkout.
pub(crate) const CHECKOUT_KERNEL: &str = "vendor/build/bundle/unkernel.wasm";

/// One run's lookups of a distro NAME and the default kernel; the release is looked up once,
/// when one of them first needs it.
pub(crate) struct Finder<'a> {
    l: &'a Lookup,
    release: Option<Release>,
}

impl<'a> Finder<'a> {
    pub(crate) fn new(l: &'a Lookup) -> Self {
        Finder { l, release: None }
    }

    pub(crate) fn cwd(&self) -> &Path {
        &self.l.cwd
    }

    fn release(&mut self, log: &dyn Fn(&str)) -> Result<&Release, String> {
        let r = match self.release.take() {
            Some(r) => r,
            None => release(self.l, log)?,
        };
        Ok(self.release.insert(r))
    }

    /// The default kernel, in `distro`'s order: the bundle under `cwd` when it is there or
    /// `cwd` is a checkout (js/cli.ts:43 takes the package's bundle), else the release's.
    pub(crate) fn kernel(&mut self, log: &dyn Fn(&str)) -> Result<PathBuf, String> {
        let bundle = self.l.cwd.join(CHECKOUT_KERNEL);
        if bundle.exists() || is_checkout(&self.l.cwd) {
            return Ok(bundle);
        }
        let l = self.l;
        release_kernel(l, self.release(log)?, log)
    }

    /// The image of the distro `name` (js/cli.ts:429-447): one in `vendor/build/distro/`, even
    /// outside a checkout; else in a checkout the build hint; else the release's.
    pub(crate) fn distro(
        &mut self,
        name: &str,
        erofs: bool,
        log: &dyn Fn(&str),
    ) -> Result<PathBuf, String> {
        let l = self.l;
        match checkout_distro(&l.cwd, name, erofs, log) {
            Ok(f) => Ok(f),
            Err(e) if is_checkout(&l.cwd) => Err(e),
            Err(_) => release_distro(l, self.release(log)?, name, log),
        }
    }
}

#[derive(Debug, PartialEq)]
pub(crate) enum Fs {
    Erofs,
    Ext4,
}

/// The superblock's offset in an erofs or ext4 image.
const SB: usize = 1024;
/// What the host reads of a distro image to check it.
pub(crate) const HEAD: u64 = 64 << 10;

/// The bytes before the first NUL, as text.
fn label(b: &[u8]) -> String {
    let end = b.iter().position(|&c| c == 0).unwrap_or(b.len());
    String::from_utf8_lossy(&b[..end]).into_owned()
}

/// The `KWDISTRO` header at the start of a distro image (js/core/block.ts:990-1000).
#[derive(Debug, PartialEq)]
pub(crate) struct DistroHeader {
    pub size: u64,
    /// The bytes from the start that a boot reads; the size: the whole image.
    pub prefetch: u64,
    /// The end of the warm set `[prefetch, background)`; 0: none.
    pub background: u64,
    pub distro: String,
    pub image: String,
}

/// The distro header of an image of `size` bytes; None without one, or of another version or
/// size (js/core/block.ts:1011-1023).
pub(crate) fn distro_header(head: &[u8], size: u64) -> Option<DistroHeader> {
    // A little-endian number.
    let le = |a: usize, b: usize| {
        (a..b)
            .rev()
            .fold(0, |n: u64, i| n << 8 | u64::from(head[i]))
    };
    if head.len() < 128 || !head.starts_with(b"KWDISTRO") {
        return None;
    }
    let len = le(12, 16);
    if le(8, 12) != 1 || len < 128 || le(16, 24) != size {
        return None;
    }
    let prefetch = le(24, 32).min(size);
    // A 136-byte header adds the warm set's end; one not past the prefetch is none.
    let end = if len >= 136 && head.len() >= 136 {
        le(128, 136).min(size)
    } else {
        0
    };
    Some(DistroHeader {
        size,
        prefetch,
        background: if end > prefetch { end } else { 0 },
        distro: label(&head[32..64]),
        image: label(&head[64..128]),
    })
}

/// The file system in the first bytes of an image and its label (js/core/distro.ts:120-131).
pub(crate) fn probe(head: &[u8]) -> Option<(Fs, String)> {
    if head.len() < SB + 136 {
        return None;
    }
    let le32 = u32::from_le_bytes([head[SB], head[SB + 1], head[SB + 2], head[SB + 3]]);
    if le32 == 0xe0f5_e1e2 {
        return Some((Fs::Erofs, label(&head[SB + 64..SB + 80])));
    }
    if u16::from_le_bytes([head[SB + 0x38], head[SB + 0x39]]) == 0xef53 {
        return Some((Fs::Ext4, label(&head[SB + 0x78..SB + 0x88])));
    }
    None
}

/// Refuses a head that is neither erofs nor ext4; another label than `kwroot` is one warning.
pub(crate) fn check_distro(head: &[u8], name: &str, log: &dyn Fn(&str)) -> Result<(), String> {
    let (_, label) =
        probe(head).ok_or_else(|| format!("{name} is neither an erofs nor an ext4 image"))?;
    if label != "kwroot" {
        log(&format!(
            "[host] distro: {name} is labelled \"{label}\", not \"kwroot\": the base initramfs will not find it"
        ));
    }
    Ok(())
}

/// The kernel has the erofs driver: its message is in the module (js/cli.ts:387-388).
pub(crate) fn has_erofs(kernel: &[u8]) -> bool {
    const MESSAGE: &[u8] = b"cannot find valid erofs superblock";
    kernel.windows(MESSAGE.len()).any(|w| w == MESSAGE)
}

/// A distro NAME, `[a-z0-9]+`.
pub fn is_name(s: &str) -> bool {
    !s.is_empty()
        && s.bytes()
            .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit())
}

/// `dir` is a source checkout.
pub(crate) fn is_checkout(dir: &Path) -> bool {
    dir.join("kernel/build.sh").exists()
}

/// A checkout's image of the distro `name` (js/cli.ts:429-439).
pub(crate) fn checkout_distro(
    dir: &Path,
    name: &str,
    erofs: bool,
    log: &dyn Fn(&str),
) -> Result<PathBuf, String> {
    let at = |ext: &str| format!("vendor/build/distro/{name}.{ext}");
    let order = if erofs {
        ["erofs", "ext4"]
    } else {
        ["ext4", "erofs"]
    };
    let Some(found) = order.map(at).into_iter().find(|f| dir.join(f).exists()) else {
        return Err(format!(
            "no image {}: build it with kernel/build.sh distro {name}, or pass an image file or URL",
            at("erofs")
        ));
    };
    if !erofs && found.ends_with(".erofs") {
        log(&format!(
            "[host] distro {name}: the kernel seems to have no erofs, and there is no {}",
            at("ext4")
        ));
    }
    Ok(dir.join(found))
}

/// The image file of `distro` and its name for messages; None without a distro or for a URL,
/// which is no file. A NAME is found by `find`, `kernel` is the kernel file's bytes, and
/// `default` says the NAME is the CLI's default (js/cli.ts:427-444 words it so).
pub(crate) fn distro_file(
    distro: &Distro,
    default: bool,
    find: &mut Finder,
    kernel: &[u8],
    log: &dyn Fn(&str),
) -> Result<Option<(PathBuf, String)>, String> {
    match distro {
        Distro::None | Distro::Url(_) => Ok(None),
        Distro::File(f) if !f.exists() => Err(format!("--distro: no file {}", f.display())),
        Distro::File(f) => Ok(Some((f.clone(), f.display().to_string()))),
        Distro::Name(n) => {
            let (how, none) = if default {
                (
                    format!("the default distro, {n}"),
                    ", --distro none the base shell without a distro",
                )
            } else {
                (format!("--distro {n}"), "")
            };
            let f = find
                .distro(n, has_erofs(kernel), log)
                .map_err(|e| format!("{how}: {e}; --distro FILE boots an image file{none}"))?;
            let shown = f
                .strip_prefix(find.cwd())
                .unwrap_or(&f)
                .display()
                .to_string();
            Ok(Some((f, shown)))
        }
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::release::tests::{at, kernel, lk, mirror, names, paths, served};
    use crate::release::url_tag;
    use crate::testdir::TempDir;
    use std::cell::RefCell;
    use std::fs;

    /// 4096 bytes with the superblock of `fs` labelled `label`.
    pub(crate) fn head(fs: Fs, label: &str) -> Vec<u8> {
        let mut h = vec![0; 4096];
        let at = match fs {
            Fs::Erofs => {
                h[1024..1028].copy_from_slice(&0xe0f5_e1e2_u32.to_le_bytes());
                1088
            }
            Fs::Ext4 => {
                h[1024 + 0x38..1024 + 0x3a].copy_from_slice(&0xef53_u16.to_le_bytes());
                1144
            }
        };
        let l = &label.as_bytes()[..label.len().min(16)];
        h[at..at + l.len()].copy_from_slice(l);
        h
    }

    /// Node's test header (test/block.test.ts:677-688): 256 bytes, `background` at 128.
    pub(crate) fn kwdistro(len: u32, size: u64, prefetch: u64, background: u64) -> Vec<u8> {
        let mut b = vec![0; 256];
        b[..8].copy_from_slice(b"KWDISTRO");
        b[8..12].copy_from_slice(&1_u32.to_le_bytes());
        b[12..16].copy_from_slice(&len.to_le_bytes());
        b[16..24].copy_from_slice(&size.to_le_bytes());
        b[24..32].copy_from_slice(&prefetch.to_le_bytes());
        b[32..38].copy_from_slice(b"debian");
        b[64..75].copy_from_slice(b"debian-13-x");
        b[128..136].copy_from_slice(&background.to_le_bytes());
        b
    }

    #[test]
    fn distro_header_rules() {
        // Node's values (test/block.test.ts:675-696).
        const MIB: u64 = 1 << 20;
        let h = |len, prefetch, background| kwdistro(len, 72 * MIB, prefetch, background);
        let want = DistroHeader {
            size: 72 * MIB,
            prefetch: 3 * MIB,
            background: 0,
            distro: "debian".into(),
            image: "debian-13-x".into(),
        };
        assert_eq!(
            distro_header(&h(128, 3 * MIB, 20 * MIB), 72 * MIB),
            Some(want)
        );
        let warm = |head: &[u8]| distro_header(head, 72 * MIB).map(|d| d.background);
        assert_eq!(warm(&h(136, 3 * MIB, 20 * MIB)), Some(20 * MIB));
        assert_eq!(warm(&h(136, 3 * MIB, 99 * MIB)), Some(72 * MIB));
        assert_eq!(warm(&h(136, 3 * MIB, 2 * MIB)), Some(0));
        assert_eq!(warm(&h(136, 3 * MIB, 20 * MIB)[..128]), Some(0));
        let prefetch = |head: &[u8]| distro_header(head, 72 * MIB).map(|d| d.prefetch);
        assert_eq!(prefetch(&h(128, 99 * MIB, 0)), Some(72 * MIB));
        // Another version, a short length, another size, no magic, fewer than 128 bytes.
        let mut v2 = h(128, 3 * MIB, 0);
        v2[8] = 2;
        let mut short = h(128, 3 * MIB, 0);
        short[12] = 127;
        let mut magic = h(128, 3 * MIB, 0);
        magic[0] = b'k';
        for head in [&v2[..], &short, &magic, &h(128, 3 * MIB, 0)[..127]] {
            assert_eq!(distro_header(head, 72 * MIB), None);
        }
        assert_eq!(distro_header(&h(128, 3 * MIB, 0), 71 * MIB), None);
        // A string without a NUL is all its bytes.
        let mut full = h(128, 3 * MIB, 0);
        full[32..64].fill(b'x');
        let d = distro_header(&full, 72 * MIB).unwrap();
        assert_eq!((d.distro.len(), d.image.as_str()), (32, "debian-13-x"));
    }

    /// Runs `f` with a log that keeps its lines.
    pub(crate) fn logged<T>(f: impl FnOnce(&dyn Fn(&str)) -> T) -> (T, Vec<String>) {
        let lines = RefCell::new(Vec::new());
        let r = f(&|l: &str| lines.borrow_mut().push(l.to_string()));
        (r, lines.into_inner())
    }

    #[test]
    fn probes_erofs_and_ext4() {
        let kw = || "kwroot".to_string();
        assert_eq!(probe(&head(Fs::Erofs, "kwroot")), Some((Fs::Erofs, kw())));
        assert_eq!(probe(&head(Fs::Ext4, "kwroot")), Some((Fs::Ext4, kw())));
        // Without a NUL the label is all 16 bytes.
        let full = "abcdefghijklmnop";
        assert_eq!(
            probe(&head(Fs::Ext4, full)),
            Some((Fs::Ext4, full.to_string()))
        );
        assert_eq!(probe(&[0; 4096]), None);
        // Shorter than the ext4 label's end (1160), as in Node.
        assert_eq!(probe(&head(Fs::Erofs, "kwroot")[..1100]), None);
    }

    #[test]
    fn a_label_other_than_kwroot_is_one_warning() {
        let (r, lines) = logged(|log| check_distro(&head(Fs::Ext4, "data"), "d.img", log));
        assert_eq!(r, Ok(()));
        assert_eq!(lines.len(), 1, "{lines:?}");
        assert!(
            lines[0].contains("d.img is labelled \"data\", not \"kwroot\""),
            "{lines:?}"
        );
        let (r, lines) = logged(|log| check_distro(&head(Fs::Erofs, "kwroot"), "d.img", log));
        assert_eq!((r, lines.len()), (Ok(()), 0));
    }

    #[test]
    fn neither_erofs_nor_ext4_is_refused() {
        let (r, lines) = logged(|log| check_distro(&[0; 4096], "d.img", log));
        let e = r.unwrap_err();
        assert!(
            e.contains("d.img is neither an erofs nor an ext4 image"),
            "{e}"
        );
        assert!(lines.is_empty(), "{lines:?}");
    }

    #[test]
    fn has_erofs_finds_the_driver_message() {
        assert!(has_erofs(b"..cannot find valid erofs superblock.."));
        assert!(!has_erofs(b"erofs"));
        assert!(!has_erofs(b""));
    }

    #[test]
    fn names_are_lowercase_letters_and_digits() {
        for n in ["alpine", "debian", "x86", "0"] {
            assert!(is_name(n), "{n}");
        }
        for n in ["", "Alpine", "a.erofs", "./a", "a/b", "a-b", "a b"] {
            assert!(!is_name(n), "{n}");
        }
    }

    #[test]
    fn checkout_lookup() {
        let dir = TempDir::new();
        assert!(!is_checkout(&dir.0));
        fs::create_dir_all(dir.0.join("kernel")).unwrap();
        fs::write(dir.0.join("kernel/build.sh"), "").unwrap();
        assert!(is_checkout(&dir.0));
        let images = dir.0.join("vendor/build/distro");
        fs::create_dir_all(&images).unwrap();
        let (erofs, ext4) = (images.join("alpine.erofs"), images.join("alpine.ext4"));
        let find = |erofs| logged(|log| checkout_distro(&dir.0, "alpine", erofs, log));

        let (r, lines) = find(true);
        let e = r.unwrap_err();
        assert!(e.contains("kernel/build.sh distro alpine"), "{e}");
        assert!(
            e.starts_with("no image vendor/build/distro/alpine.erofs: "),
            "{e}"
        );
        assert!(lines.is_empty(), "{lines:?}");

        fs::write(&erofs, "").unwrap();
        assert_eq!(find(true), (Ok(erofs.clone()), vec![]));
        let (r, lines) = find(false);
        assert_eq!(r, Ok(erofs.clone()));
        assert_eq!(lines.len(), 1, "{lines:?}");
        assert!(
            lines[0].contains("seems to have no erofs")
                && lines[0].contains("vendor/build/distro/alpine.ext4"),
            "{lines:?}"
        );

        fs::write(&ext4, "").unwrap();
        assert_eq!(find(false), (Ok(ext4.clone()), vec![]));
        assert_eq!(find(true), (Ok(erofs), vec![]));
        fs::remove_file(images.join("alpine.erofs")).unwrap();
        assert_eq!(find(true), (Ok(ext4), vec![]));
    }

    #[test]
    fn in_a_checkout_the_release_is_not_used() {
        let (dir, s) = (TempDir::new(), mirror(|_| {}, &[]));
        fs::create_dir_all(dir.0.join("kernel")).unwrap();
        fs::write(dir.0.join("kernel/build.sh"), "").unwrap();
        let l = lk(&dir, at(&s));
        let mut find = Finder::new(&l);
        let (r, lines) = logged(|log| find.distro("alpine", true, log));
        let e = r.unwrap_err();
        assert!(e.contains("kernel/build.sh distro alpine"), "{e}");
        let (k, more) = logged(|log| find.kernel(log));
        assert_eq!(k, Ok(dir.0.join(CHECKOUT_KERNEL)));
        assert!(lines.is_empty() && more.is_empty(), "{lines:?} {more:?}");
        assert_eq!(s.log(), []);
        assert!(names(&dir.cache()).is_empty());
    }

    #[test]
    fn an_image_in_vendor_is_used_outside_a_checkout() {
        // js/cli.ts:433-437 looks for the file before it asks whether this is a checkout.
        let (dir, s) = (TempDir::new(), mirror(|_| {}, &[]));
        let images = dir.0.join("vendor/build/distro");
        fs::create_dir_all(&images).unwrap();
        fs::write(images.join("alpine.ext4"), "").unwrap();
        let bundle = dir.0.join(CHECKOUT_KERNEL);
        fs::create_dir_all(bundle.parent().unwrap()).unwrap();
        fs::write(&bundle, "").unwrap();
        let l = lk(&dir, at(&s));
        let mut find = Finder::new(&l);
        let (r, lines) = logged(|log| find.distro("alpine", false, log));
        assert_eq!(r, Ok(images.join("alpine.ext4")));
        // The same order for the default kernel.
        let (k, more) = logged(|log| find.kernel(log));
        assert_eq!(k, Ok(bundle));
        assert!(lines.is_empty() && more.is_empty(), "{lines:?} {more:?}");
        assert_eq!(s.log(), []);
        assert!(names(&dir.cache()).is_empty());
    }

    #[test]
    fn the_default_kernel_comes_from_page_json() {
        let (dir, s) = (TempDir::new(), mirror(|_| {}, &[]));
        let l = lk(&dir, at(&s));
        let mut find = Finder::new(&l);
        let (k, lines) = logged(|log| find.kernel(log));
        let tag = dir.cache().join(url_tag(&s.origin()));
        assert_eq!(k, Ok(tag.join("unkernel-up.wasm")));
        assert_eq!(fs::read(tag.join("unkernel-up.wasm")).unwrap(), kernel());
        assert_eq!(paths(&s), ["/page.json", "/unkernel-up.wasm"]);
        assert_eq!(lines.len(), 2, "{lines:?}");
        // The same run's distro takes the same release: no second release line.
        let (d, more) = logged(|log| find.distro("alpine", true, log));
        assert_eq!(d, Ok(tag.join("alpine.erofs")));
        assert_eq!(more.len(), 1, "{more:?}");
        assert!(more[0].starts_with("[host] downloaded "), "{more:?}");
        // A flipped byte.
        let s = mirror(|f| served(f, "unkernel-up.wasm")[7] ^= 1, &[]);
        let dir = TempDir::new();
        let l = lk(&dir, at(&s));
        let (r, _) = logged(|log| Finder::new(&l).kernel(log));
        let e = r.unwrap_err();
        assert!(e.contains("page.json says"), "{e}");
        assert_eq!(
            names(&dir.cache().join(url_tag(&s.origin()))),
            ["page.json"]
        );
    }
}
