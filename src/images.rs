// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Distro images: what file system a head holds, and where a distro NAME is found.

use std::path::{Path, PathBuf};

use crate::machine::Distro;

#[derive(Debug, PartialEq)]
pub(crate) enum Fs {
    Erofs,
    Ext4,
}

/// The superblock's offset in an erofs or ext4 image.
const SB: usize = 1024;
/// What the host reads of a distro image to check it.
pub(crate) const HEAD: u64 = 64 << 10;

/// The file system in the first bytes of an image and its label (js/core/distro.ts:120-131).
pub(crate) fn probe(head: &[u8]) -> Option<(Fs, String)> {
    if head.len() < SB + 136 {
        return None;
    }
    let label = |b: &[u8]| {
        let end = b.iter().position(|&c| c == 0).unwrap_or(b.len());
        String::from_utf8_lossy(&b[..end]).into_owned()
    };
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
            "no image {}: build it with kernel/build.sh distro {name}, or pass an image file or URL; --distro FILE boots an image file, --distro none the base shell without a distro",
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

/// The image file of `distro` and its name for messages; None without a distro. `cwd` is the
/// checkout of a NAME, `kernel` the kernel file's bytes.
pub(crate) fn distro_file(
    distro: &Distro,
    cwd: &Path,
    kernel: &[u8],
    log: &dyn Fn(&str),
) -> Result<Option<(PathBuf, String)>, String> {
    match distro {
        Distro::None => Ok(None),
        Distro::File(f) if !f.exists() => Err(format!("--distro: no file {}", f.display())),
        Distro::File(f) => Ok(Some((f.clone(), f.display().to_string()))),
        Distro::Url(u) => Err(format!(
            "distro {u}: images over HTTP are not in this host yet"
        )),
        Distro::Name(n) if !is_checkout(cwd) => Err(format!(
            "distro {n}: a distro NAME outside a source checkout comes from the release: not in this host yet; pass --distro FILE"
        )),
        Distro::Name(n) => {
            let f = checkout_distro(cwd, n, has_erofs(kernel), log)
                .map_err(|e| format!("distro {n}: {e}"))?;
            let shown = f.strip_prefix(cwd).unwrap_or(&f).display().to_string();
            Ok(Some((f, shown)))
        }
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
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

    /// Runs `f` with a log that keeps its lines.
    fn logged<T>(f: impl FnOnce(&dyn Fn(&str)) -> T) -> (T, Vec<String>) {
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
}
