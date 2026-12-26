// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Archives in and out of a sandbox: the checks and the rewrite of a pushed tar, the count of a
//! pulled one, and the guest commands that unpack and pack them. Neither tar is trusted: a pushed
//! one is the caller's, a pulled one the guest's.

use std::collections::{HashMap, HashSet};
use std::ffi::OsStr;
use std::fmt;
use std::io::{self, Read};
use std::os::unix::ffi::OsStrExt;
use std::path::Path;
use std::thread;
use std::time::Duration;

use tar::{Archive, Builder, EntryType, Header};
use wasmkernel_sandbox::{Cmd, Error as LibError, Exit, Limits, Output, Sandbox, Who};

use crate::names;
use crate::service::MAX_FILE_BYTES;

/// The most bytes of files one archive holds.
pub const ARCHIVE_CAP_BYTES: u64 = 256 << 20;
/// The most entries one archive holds.
pub const ARCHIVE_CAP_ENTRIES: u32 = 20_000;
/// The most bytes of tar one call takes or gives: the files' cap, and room for the headers and
/// the padding of every entry.
pub const ARCHIVE_TAR_LIMIT: u64 = ARCHIVE_CAP_BYTES + (64 << 20);
/// The home of the image's user `user`, where a relative path starts.
pub const USER_HOME: &str = "/home/user";
/// The pack command's exit when its path is neither a folder nor a file.
pub const MISSING: u8 = 66;
/// Where a push's parts wait: on the sandbox's disk, as /tmp is a tmpfs of half its RAM.
const PARTS_ROOT: &str = "/var/tmp";
/// The stderr an archive command keeps.
const STDERR_KEEP: usize = 64 << 10;
/// How much of a name an error shows.
const SHOWN: usize = 256;
/// The most links one walk follows: Linux's bound before `ELOOP`.
const MAX_HOPS: usize = 40;

/// Why a pushed archive is refused.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ArchiveError {
    OverEntries,
    OverBytes,
    /// An entry that would land outside the target folder: its name, and a symlink's target.
    Escapes(String),
    /// An entry other than a file, a folder or a symlink.
    NotAllowed {
        path: String,
        kind: String,
    },
    Malformed(String),
}

impl fmt::Display for ArchiveError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::OverEntries => write!(
                f,
                "the archive has over {ARCHIVE_CAP_ENTRIES} entries, the cap"
            ),
            Self::OverBytes => write!(f, "the archive has over {ARCHIVE_CAP_BYTES} bytes, the cap"),
            Self::Escapes(path) => write!(f, "the entry {path} leaves the target folder"),
            Self::NotAllowed { path, kind } => write!(
                f,
                "the entry {path} is a {kind}: an archive may hold files, folders and symlinks only"
            ),
            Self::Malformed(why) => write!(f, "the archive is malformed: {why}"),
        }
    }
}

impl std::error::Error for ArchiveError {}

/// A pushed archive as the guest unpacks it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Normalized {
    pub tar: Vec<u8>,
    /// Its regular files.
    pub files: u32,
    /// Their bytes.
    pub bytes: u64,
}

/// What a pulled tar holds.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Contents {
    pub entries: u32,
    /// The bytes of its regular files.
    pub bytes: u64,
}

/// The pack command's end: its tar, read up to `ARCHIVE_TAR_LIMIT` bytes.
#[derive(Debug)]
pub struct Packed {
    pub exit: Exit,
    pub tar: Vec<u8>,
    /// The tar went past `ARCHIVE_TAR_LIMIT`; the command was killed.
    pub over: bool,
    /// The stream failed before its end.
    pub broke: Option<String>,
    pub stderr: Vec<u8>,
}

/// Checks a pushed tar and writes it anew for the guest: regular files 0644, folders 0755 and
/// symlinks, owned by 0:0, their mtimes kept; the root folder's own entry and pax global headers
/// are left out. Refused: an absolute name, a `..` part, a symlink whose target leaves the root
/// (by path rules from its folder, through the archive's own links, once all are read), an entry
/// at or under a path an earlier entry made a symlink, a file or symlink at a path an earlier
/// entry made or used as a folder, any other kind of entry, and an archive past a cap.
pub fn normalize(tar: &[u8]) -> Result<Normalized, ArchiveError> {
    let mut archive = Archive::new(tar);
    let mut out = Builder::new(Vec::with_capacity(tar.len()));
    let mut symlinks: HashSet<Vec<u8>> = HashSet::new();
    let mut folders = Folders::default();
    // Each symlink's path, target and name as shown, for the walk once all are read.
    let mut links: Vec<(Vec<u8>, Vec<u8>, String)> = Vec::new();
    let (mut entries, mut files, mut bytes) = (0u32, 0u32, 0u64);
    for entry in archive.entries().map_err(malformed)? {
        let mut entry = entry.map_err(malformed)?;
        let kind = entry.header().entry_type();
        if kind == EntryType::XGlobalHeader {
            continue;
        }
        entries += 1;
        if entries > ARCHIVE_CAP_ENTRIES {
            return Err(ArchiveError::OverEntries);
        }
        let name = entry.path_bytes().into_owned();
        let shown = shown(&name);
        if name.contains(&0) {
            return Err(ArchiveError::Malformed(format!(
                "the name {shown} has a NUL byte"
            )));
        }
        let parts = parts(&name).ok_or_else(|| ArchiveError::Escapes(shown.clone()))?;
        let path = parts.join(&b'/');
        if !matches!(
            kind,
            EntryType::Regular | EntryType::Continuous | EntryType::Directory | EntryType::Symlink
        ) {
            return Err(ArchiveError::NotAllowed {
                path: shown,
                kind: kind_name(kind),
            });
        }
        if at_or_under(&symlinks, &path) {
            return Err(ArchiveError::Escapes(shown));
        }
        if path.is_empty() {
            if kind == EntryType::Directory {
                continue;
            }
            return Err(ArchiveError::Malformed(format!(
                "the entry {shown} names the target folder itself"
            )));
        }
        // The guest keeps such a folder, so the link walk below would follow a link never made.
        if kind == EntryType::Directory {
            folders.add(&parts);
        } else if folders.has(&parts) {
            return Err(ArchiveError::Escapes(shown));
        } else {
            folders.add(&parts[..parts.len() - 1]);
        }
        let mtime = entry.header().mtime().map_err(malformed)?;
        let at = Path::new(OsStr::from_bytes(&path));
        match kind {
            EntryType::Directory => {
                let mut header = header(EntryType::Directory, 0o755, mtime, 0);
                out.append_data(&mut header, at, io::empty())
                    .map_err(malformed)?;
            }
            EntryType::Symlink => {
                let target = entry.link_name_bytes().unwrap_or_default().into_owned();
                if target.is_empty() || target.contains(&0) {
                    return Err(ArchiveError::Malformed(format!(
                        "the symlink {shown} has no target or a NUL byte in it"
                    )));
                }
                let mut header = header(EntryType::Symlink, 0o777, mtime, 0);
                let to = Path::new(OsStr::from_bytes(&target));
                out.append_link(&mut header, at, to).map_err(malformed)?;
                symlinks.insert(path.clone());
                links.push((path, target, shown));
            }
            _ => {
                let size = entry.size();
                bytes = bytes.saturating_add(size);
                if bytes > ARCHIVE_CAP_BYTES {
                    return Err(ArchiveError::OverBytes);
                }
                files += 1;
                let mut header = header(EntryType::Regular, 0o644, mtime, size);
                let mut data = Counted {
                    inner: &mut entry,
                    read: 0,
                };
                out.append_data(&mut header, at, &mut data)
                    .map_err(malformed)?;
                if data.read != size {
                    return Err(ArchiveError::Malformed(format!(
                        "the file {shown} is cut short"
                    )));
                }
            }
        }
    }
    // A later entry can make an earlier link's target pass through it, so links are walked last.
    let tree = Links::new(&links);
    let mut walked = vec![Walked::No; links.len()];
    for (i, (_, target, shown)) in links.iter().enumerate() {
        if tree.walk(i, &mut walked, 0).is_none() {
            let out = format!("{shown} -> {}", self::shown(target));
            return Err(ArchiveError::Escapes(out));
        }
    }
    let tar = out.into_inner().map_err(malformed)?;
    Ok(Normalized { tar, files, bytes })
}

/// The folders earlier entries made or were in, as a tree of names (node 0 is the root), so a
/// deep name costs its length once, not once per folder above it.
#[derive(Default)]
struct Folders(HashMap<(usize, Vec<u8>), usize>);

impl Folders {
    /// Records `parts` and each folder above it as folders.
    fn add(&mut self, parts: &[&[u8]]) {
        let mut node = 0;
        for &name in parts {
            let next = self.0.len() + 1;
            node = *self.0.entry((node, name.to_vec())).or_insert(next);
        }
    }

    /// Whether an earlier entry made or used `parts` as a folder.
    fn has(&self, parts: &[&[u8]]) -> bool {
        let mut node = 0;
        parts
            .iter()
            .all(|&name| match self.0.get(&(node, name.to_vec())) {
                Some(&next) => {
                    node = next;
                    true
                }
                None => false,
            })
    }
}

/// Where a walk is: a node of `Links`, and how many names below it, which no link is under.
type At = (usize, usize);

#[derive(Clone, Copy)]
enum Walked {
    No,
    Now,
    /// Where the link's target leads, and the links it followed on the way.
    To(At, usize),
}

/// The archive's symlinks as a tree of their paths: a name the tree does not have holds no link,
/// so the walk counts it, and a target is walked once, in steps of one lookup each.
struct Links<'a> {
    /// Each node's parent; node 0 is the root.
    parent: Vec<usize>,
    child: HashMap<(usize, &'a [u8]), usize>,
    /// The link at a node, by its index.
    link: HashMap<usize, usize>,
    /// Each link's folder and target.
    from: Vec<(usize, &'a [u8])>,
}

impl<'a> Links<'a> {
    fn new(links: &'a [(Vec<u8>, Vec<u8>, String)]) -> Links<'a> {
        let mut tree = Links {
            parent: vec![0],
            child: HashMap::new(),
            link: HashMap::new(),
            from: Vec::new(),
        };
        for (i, (path, target, _)) in links.iter().enumerate() {
            let (mut folder, mut node) = (0, 0);
            for name in path.split(|&b| b == b'/') {
                folder = node;
                let next = tree.parent.len();
                node = *tree.child.entry((node, name)).or_insert(next);
                if node == next {
                    tree.parent.push(folder);
                }
            }
            tree.link.insert(node, i);
            tree.from.push((folder, target.as_slice()));
        }
        tree
    }

    /// Where link `i` leads by path rules from its folder, following the archive's links met on
    /// the way, and how many it followed; None when a step leaves the root, on a cycle, or past
    /// `MAX_HOPS` links (`depth` of them, nested, are being followed already).
    fn walk(&self, i: usize, walked: &mut [Walked], depth: usize) -> Option<(At, usize)> {
        match walked[i] {
            Walked::To(at, hops) => return Some((at, hops)),
            Walked::Now => return None,
            Walked::No if depth > MAX_HOPS => return None,
            Walked::No => walked[i] = Walked::Now,
        }
        let (folder, target) = self.from[i];
        if target.first() == Some(&b'/') {
            return None;
        }
        let (mut at, mut hops) = ((folder, 0), 0);
        for name in target.split(|&b| b == b'/') {
            match name {
                b"" | b"." => {}
                b".." if at.1 > 0 => at.1 -= 1,
                b".." if at.0 == 0 => return None,
                b".." => at = (self.parent[at.0], 0),
                _ if at.1 > 0 => at.1 += 1,
                name => match self.child.get(&(at.0, name)) {
                    None => at.1 = 1,
                    Some(&node) => match self.link.get(&node) {
                        None => at.0 = node,
                        Some(&j) => {
                            let (to, more) = self.walk(j, walked, depth + 1)?;
                            hops += 1 + more;
                            if hops > MAX_HOPS {
                                return None;
                            }
                            at = to;
                        }
                    },
                },
            }
        }
        walked[i] = Walked::To(at, hops);
        Some((at, hops))
    }
}

/// Counts a pulled tar's entries and the bytes of its regular files, within the caps.
pub fn contents(tar: &[u8]) -> Result<Contents, ArchiveError> {
    let mut archive = Archive::new(tar);
    let (mut entries, mut bytes) = (0u32, 0u64);
    for entry in archive.entries().map_err(malformed)? {
        let entry = entry.map_err(malformed)?;
        let kind = entry.header().entry_type();
        if kind == EntryType::XGlobalHeader {
            continue;
        }
        entries += 1;
        if entries > ARCHIVE_CAP_ENTRIES {
            return Err(ArchiveError::OverEntries);
        }
        if matches!(kind, EntryType::Regular | EntryType::Continuous) {
            bytes = bytes.saturating_add(entry.size());
            if bytes > ARCHIVE_CAP_BYTES {
                return Err(ArchiveError::OverBytes);
            }
        }
    }
    Ok(Contents { entries, bytes })
}

/// The regular files of a tar and their bytes: of a normalized tar, what `normalize` counted.
pub fn files(tar: &[u8]) -> Result<(u32, u64), ArchiveError> {
    let mut archive = Archive::new(tar);
    let (mut files, mut bytes) = (0u32, 0u64);
    for entry in archive.entries().map_err(malformed)? {
        let entry = entry.map_err(malformed)?;
        if matches!(
            entry.header().entry_type(),
            EntryType::Regular | EntryType::Continuous
        ) {
            files = files.saturating_add(1);
            bytes = bytes.saturating_add(entry.size());
        }
    }
    Ok((files, bytes))
}

fn malformed(e: io::Error) -> ArchiveError {
    ArchiveError::Malformed(e.to_string())
}

/// A name for a message: lossy UTF-8, cut at `SHOWN` characters.
fn shown(name: &[u8]) -> String {
    let text = String::from_utf8_lossy(name);
    match text.char_indices().nth(SHOWN) {
        Some((end, _)) => format!("{}...", &text[..end]),
        None => text.into_owned(),
    }
}

/// The parts of a name without empty and `.` ones; None for an absolute name or a `..` part.
fn parts(name: &[u8]) -> Option<Vec<&[u8]>> {
    if name.first() == Some(&b'/') {
        return None;
    }
    let mut parts = Vec::new();
    for part in name.split(|&b| b == b'/') {
        match part {
            b"" | b"." => {}
            b".." => return None,
            part => parts.push(part),
        }
    }
    Some(parts)
}

/// True when `path` or a folder above it is a symlink of the archive.
fn at_or_under(symlinks: &HashSet<Vec<u8>>, path: &[u8]) -> bool {
    symlinks.contains(path)
        || path
            .iter()
            .enumerate()
            .any(|(at, &b)| b == b'/' && symlinks.contains(&path[..at]))
}

fn kind_name(kind: EntryType) -> String {
    match kind {
        EntryType::Link => "hard link".into(),
        EntryType::Char => "character device".into(),
        EntryType::Block => "block device".into(),
        EntryType::Fifo => "FIFO".into(),
        EntryType::GNUSparse => "sparse file".into(),
        other => format!("type {:?} entry", char::from(other.as_byte())),
    }
}

/// A header of the normalized tar, owned by 0:0.
fn header(kind: EntryType, mode: u32, mtime: u64, size: u64) -> Header {
    let mut h = Header::new_gnu();
    h.set_entry_type(kind);
    h.set_mode(mode);
    h.set_uid(0);
    h.set_gid(0);
    h.set_mtime(mtime);
    h.set_size(size);
    h
}

/// A reader that counts what it gave, so a file cut short is seen.
struct Counted<R> {
    inner: R,
    read: u64,
}

impl<R: Read> Read for Counted<R> {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        let n = self.inner.read(buf)?;
        self.read += n as u64;
        Ok(n)
    }
}

/// `path` in the guest: as it is when absolute, else from `USER_HOME`; the text of a bad one.
pub fn guest_path(path: &str) -> Result<String, String> {
    if path.is_empty() {
        return Err("the path is empty: name a file or folder in the sandbox".into());
    }
    if path.contains('\0') {
        return Err("the path has a NUL byte".into());
    }
    Ok(match path.starts_with('/') {
        true => path.to_string(),
        false => format!("{USER_HOME}/{path}"),
    })
}

/// `s` as one shell word: single-quoted, each `'` as `'\''`.
pub fn quote(s: &str) -> String {
    format!("'{}'", s.replace('\'', r"'\''"))
}

// The commands below run fresh, and each ends in `exec` or clears the wrapper's `EXIT` trap, so
// the agent's kept shell state is neither read nor written.

/// Unpacks the parts, in order, at `target`, making it first. `-o`: the files are the unpacking
/// user's, not the archive's 0:0.
pub fn unpack_script(parts: &[String], target: &str) -> String {
    let parts: Vec<String> = parts.iter().map(|p| quote(p)).collect();
    let target = quote(target);
    format!(
        "trap - EXIT\nmkdir -p -- {target} && cat -- {} | tar -x -o -f - -C {target}",
        parts.join(" ")
    )
}

/// Writes a tar of `target` to stdout: a folder's contents as `./`, a file (or a symlink) as
/// itself; exits `MISSING` when there is neither.
pub fn pack_script(target: &str) -> String {
    let trimmed = target.trim_end_matches('/');
    let (parent, base) = match trimmed.rfind('/') {
        Some(0) => ("/", &trimmed[1..]),
        Some(at) => (&trimmed[..at], &trimmed[at + 1..]),
        None => (".", trimmed),
    };
    let (t, parent, base) = (quote(target), quote(parent), quote(base));
    format!(
        "trap - EXIT\n\
         if [ -d {t} ]; then exec tar -c -f - -C {t} .; fi\n\
         if [ -e {t} ] || [ -h {t} ]; then exec tar -c -f - -C {parent} -- {base}; fi\n\
         exit {MISSING}"
    )
}

/// Makes the parts folder, readable by `user`, and `PARTS_ROOT` when the image has none.
fn mkdir_script(dir: &str) -> String {
    format!(
        "trap - EXIT\nmkdir -p {PARTS_ROOT} && exec mkdir -m 0755 -- {}",
        quote(dir)
    )
}

fn rm_script(dir: &str) -> String {
    format!("exec rm -rf -- {}", quote(dir))
}

/// What a failed archive command said: its stderr, else how it ended.
pub fn failure(stderr: &[u8], exit: Exit) -> String {
    let text = String::from_utf8_lossy(stderr);
    let text = text.trim();
    if !text.is_empty() {
        return text.to_string();
    }
    match exit {
        Exit::Status(n) => format!("exit status {n}"),
        Exit::Signal(n) => format!("signal {n}"),
        Exit::TimedOut => "timed out".into(),
        Exit::Interrupted => "interrupted".into(),
    }
}

/// Unpacks a normalized `tar` at `target`, as `user` or, with `as_root`, as root: the output of
/// the first command that failed, else the unpack's, which runs under `limit`. The tar goes in
/// parts of at most the library's file cap, written as root to a fresh folder in `PARTS_ROOT`,
/// which root removes whatever the result.
pub fn unpack(
    sandbox: &Sandbox,
    tar: &[u8],
    target: &str,
    as_root: bool,
    limit: Duration,
) -> Result<Output, LibError> {
    let dir = format!("{PARTS_ROOT}/.kw-archive-{}", names::random_hex(8));
    let unpacked = unpack_parts(sandbox, &dir, tar, target, as_root, limit);
    // An unpack as `user` cannot remove root's folder, and one killed at its limit runs no trap.
    let removed = sandbox.run(Cmd::new(rm_script(&dir)).root().fresh(), Limits::default());
    match removed {
        Ok(out) if out.exit == Exit::Status(0) => {}
        Err(LibError::SandboxEnded(_)) => {}
        Ok(out) => eprintln!(
            "wasmkernel-server: warning: the archive parts {dir} in sandbox {} were not removed: {}",
            sandbox.name(),
            failure(&out.stderr, out.exit)
        ),
        Err(e) => eprintln!(
            "wasmkernel-server: warning: the archive parts {dir} in sandbox {} were not removed: {e}",
            sandbox.name()
        ),
    }
    unpacked
}

fn unpack_parts(
    sandbox: &Sandbox,
    dir: &str,
    tar: &[u8],
    target: &str,
    as_root: bool,
    limit: Duration,
) -> Result<Output, LibError> {
    let made = sandbox.run(
        Cmd::new(mkdir_script(dir)).root().fresh(),
        Limits::default(),
    )?;
    if made.exit != Exit::Status(0) {
        return Ok(made);
    }
    let mut parts = Vec::new();
    for (at, part) in tar.chunks(MAX_FILE_BYTES).enumerate() {
        let file = format!("{dir}/part-{at:04}");
        sandbox.write_file(&file, part, Who::Root)?;
        parts.push(file);
    }
    let mut cmd = Cmd::new(unpack_script(&parts, target)).fresh();
    if as_root {
        cmd = cmd.root();
    }
    let limits = Limits {
        time: Some(limit),
        output_bytes: Some(STDERR_KEEP),
    };
    sandbox.run(cmd, limits)
}

/// Packs `target` as root under `limit`. Stdout is read as a stream, so the output cap does not
/// cut it; past `ARCHIVE_TAR_LIMIT` the command is killed and the rest is not read.
pub fn pack(sandbox: &Sandbox, target: &str, limit: Duration) -> Result<Packed, LibError> {
    let cmd = Cmd::new(pack_script(target)).root().fresh();
    let mut running = sandbox.spawn(cmd, Limits::time(limit))?;
    let (Some(mut out), Some(err)) = (running.take_stdout(), running.take_stderr()) else {
        running.kill();
        return Err(LibError::Other(
            "the pack command has no output streams".into(),
        ));
    };
    let (tar, broke, stderr) = thread::scope(|s| {
        // Read beside stdout, so a full stderr pipe never stalls the guest.
        let kept = s.spawn(move || keep_first(err, STDERR_KEEP));
        let mut tar = Vec::new();
        let read = (&mut out).take(ARCHIVE_TAR_LIMIT + 1).read_to_end(&mut tar);
        if tar.len() as u64 > ARCHIVE_TAR_LIMIT {
            running.kill();
        }
        drop(out);
        let stderr = kept.join().unwrap_or_default();
        (tar, read.err().map(|e| e.to_string()), stderr)
    });
    let exit = running.wait()?;
    let over = tar.len() as u64 > ARCHIVE_TAR_LIMIT;
    Ok(Packed {
        exit,
        tar,
        over,
        broke,
        stderr,
    })
}

/// The first `cap` bytes of a stream, read to its end.
fn keep_first(mut stream: impl Read, cap: usize) -> Vec<u8> {
    let (mut kept, mut buf) = (Vec::new(), [0u8; 8 << 10]);
    loop {
        match stream.read(&mut buf) {
            Ok(0) | Err(_) => return kept,
            Ok(n) => {
                let room = cap.saturating_sub(kept.len()).min(n);
                kept.extend_from_slice(&buf[..room]);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const MTIME: u64 = 1_000_000_000;

    /// One entry as a raw header and its data, the name and the target copied in as they are:
    /// mode 0777, owned by 1000:1000.
    fn raw(name: &[u8], kind: EntryType, data: &[u8], link: &[u8]) -> Vec<u8> {
        let mut h = Header::new_gnu();
        h.set_entry_type(kind);
        h.set_mode(0o777);
        h.set_uid(1000);
        h.set_gid(1000);
        h.set_mtime(MTIME);
        h.set_size(data.len() as u64);
        let old = h.as_old_mut();
        old.name[..name.len()].copy_from_slice(name);
        old.linkname[..link.len()].copy_from_slice(link);
        h.set_cksum();
        let mut out = h.as_bytes().to_vec();
        out.extend_from_slice(data);
        out.resize(out.len().next_multiple_of(512), 0);
        out
    }

    fn file(name: &str, data: &[u8]) -> Vec<u8> {
        raw(name.as_bytes(), EntryType::Regular, data, b"")
    }

    fn dir(name: &str) -> Vec<u8> {
        raw(name.as_bytes(), EntryType::Directory, b"", b"")
    }

    fn symlink(name: &str, target: &str) -> Vec<u8> {
        raw(name.as_bytes(), EntryType::Symlink, b"", target.as_bytes())
    }

    /// The entries and the end of the archive.
    fn tar_of(entries: &[Vec<u8>]) -> Vec<u8> {
        let mut out = entries.concat();
        out.extend_from_slice(&[0; 1024]);
        out
    }

    /// Each entry of a tar: its name, type, mode, owner, mtime, target and data.
    #[derive(Debug, PartialEq, Eq)]
    struct Seen {
        name: String,
        kind: EntryType,
        mode: u32,
        owner: (u64, u64),
        mtime: u64,
        link: Option<String>,
        data: Vec<u8>,
    }

    fn seen(tar: &[u8]) -> Vec<Seen> {
        let mut archive = Archive::new(tar);
        let mut all = Vec::new();
        for entry in archive.entries().unwrap() {
            let mut entry = entry.unwrap();
            let h = entry.header();
            let (kind, mode, mtime) = (h.entry_type(), h.mode().unwrap(), h.mtime().unwrap());
            let owner = (h.uid().unwrap(), h.gid().unwrap());
            let name = String::from_utf8(entry.path_bytes().into_owned()).unwrap();
            let link = entry
                .link_name_bytes()
                .map(|l| String::from_utf8(l.into_owned()).unwrap());
            let mut data = Vec::new();
            std::io::Read::read_to_end(&mut entry, &mut data).unwrap();
            all.push(Seen {
                name,
                kind,
                mode,
                owner,
                mtime,
                link,
                data,
            });
        }
        all
    }

    fn escapes(name: &str) -> Result<Normalized, ArchiveError> {
        Err(ArchiveError::Escapes(name.into()))
    }

    #[test]
    fn a_dotdot_part_is_refused() {
        for name in ["../x", "a/../../x", "a/..", "a/../b", "./../x"] {
            let tar = tar_of(&[file("ok", b"1"), file(name, b"2")]);
            assert_eq!(normalize(&tar), escapes(name), "{name}");
        }
        let tar = tar_of(&[dir("a/../d")]);
        assert_eq!(normalize(&tar), escapes("a/../d"));
    }

    #[test]
    fn an_absolute_path_is_refused() {
        for name in ["/etc/passwd", "//x", "/"] {
            let tar = tar_of(&[file(name, b"x")]);
            assert_eq!(normalize(&tar), escapes(name), "{name}");
        }
    }

    #[test]
    fn a_symlink_out_is_refused_and_one_inside_is_kept() {
        for (name, target) in [
            ("a/l", "../../etc"),
            ("l", "/etc/passwd"),
            ("l", ".."),
            ("a/b/l", "../../../x"),
            ("l", "x/../../y"),
        ] {
            let tar = tar_of(&[dir("a"), symlink(name, target)]);
            let shown = format!("{name} -> {target}");
            assert_eq!(normalize(&tar), escapes(&shown), "{shown}");
        }
        let tar = tar_of(&[
            symlink("a/b/l", "../../x"),
            symlink("up", "a/../b"),
            symlink("here", "."),
        ]);
        let n = normalize(&tar).unwrap();
        let links: Vec<_> = seen(&n.tar)
            .into_iter()
            .map(|s| (s.name, s.kind, s.link))
            .collect();
        let link = |name: &str, target: &str| {
            (
                name.to_string(),
                EntryType::Symlink,
                Some(target.to_string()),
            )
        };
        let want = [
            link("a/b/l", "../../x"),
            link("up", "a/../b"),
            link("here", "."),
        ];
        assert_eq!(links, want);
        assert_eq!((n.files, n.bytes), (0, 0));
    }

    #[test]
    fn a_symlink_is_followed_through_the_archives_own_links() {
        let chain = |n: usize| -> Vec<Vec<u8>> {
            let mut links: Vec<_> = (0..n)
                .map(|i| symlink(&format!("c{i}"), &format!("c{}", i + 1)))
                .collect();
            links.push(symlink(&format!("c{n}"), "x"));
            links
        };
        let mut wrong = Vec::new();
        for (case, entries, refused) in [
            (
                "through a link to the root",
                vec![symlink("s", "."), symlink("t", "s/..")],
                "t -> s/..",
            ),
            (
                "its link later",
                vec![symlink("t", "s/.."), symlink("s", ".")],
                "t -> s/..",
            ),
            (
                "up through a deep link",
                vec![
                    dir("a"),
                    dir("a/b"),
                    symlink("a/b/s", "../.."),
                    symlink("t", "a/b/s/../../.."),
                ],
                "t -> a/b/s/../../..",
            ),
            (
                "a cycle",
                vec![symlink("a", "b"), symlink("b", "a")],
                "a -> b",
            ),
            ("itself", vec![symlink("l", "l")], "l -> l"),
            ("41 links in a row", chain(41), "c0 -> c1"),
        ] {
            let got = normalize(&tar_of(&entries)).map(|n| n.files);
            if got != Err(ArchiveError::Escapes(refused.into())) {
                wrong.push(format!("{case}: {got:?}"));
            }
        }
        assert!(wrong.is_empty(), "{wrong:#?}");
        // pnpm's layout: links that pass through links inside the archive are kept.
        let pnpm = tar_of(&[
            file("node_modules/.pnpm/foo@1/node_modules/foo/bin/x", b"x"),
            symlink(
                "node_modules/.pnpm/foo@1/node_modules/bar",
                "../../bar@2/node_modules/bar",
            ),
            symlink("node_modules/foo", ".pnpm/foo@1/node_modules/foo"),
            symlink("node_modules/.bin/x", "../foo/bin/x"),
            symlink("node_modules/.bin/up", "../foo/../../node_modules"),
        ]);
        assert_eq!(normalize(&pnpm).map(|n| n.files), Ok(1));
        assert_eq!(normalize(&tar_of(&chain(40))).map(|n| n.files), Ok(0));
        let inside = tar_of(&[
            symlink("s", "."),
            symlink("t", "s/x"),
            symlink("u", "t/../s"),
        ]);
        assert_eq!(normalize(&inside).map(|n| n.files), Ok(0));
    }

    #[test]
    fn an_entry_under_an_archive_symlink_is_refused() {
        let ok = || [dir("sub"), symlink("l", "sub")];
        for (case, entry, name) in [
            ("a file under it", file("l/x", b"x"), "l/x"),
            ("a folder under it", dir("l/d/"), "l/d/"),
            ("a file deeper", file("l/d/x", b"x"), "l/d/x"),
            ("the link again as a file", file("l", b"x"), "l"),
            ("the link again as a folder", dir("l"), "l"),
            ("its dot path", file("./l/x", b"x"), "./l/x"),
        ] {
            let tar = tar_of(&[ok()[0].clone(), ok()[1].clone(), entry]);
            assert_eq!(normalize(&tar), escapes(name), "{case}");
        }
        // A name that only starts like the link's is not under it.
        let tar = tar_of(&[dir("sub"), symlink("l", "sub"), file("lx/y", b"y")]);
        assert_eq!(normalize(&tar).map(|n| n.files), Ok(1));
    }

    #[test]
    fn a_link_over_an_earlier_folder_is_refused() {
        for (case, entries, name) in [
            (
                "a link over a folder that hides a link out",
                vec![
                    dir("a/"),
                    symlink("t", "a/../../.."),
                    symlink("a", "x/../b/c/d/e"),
                ],
                "a",
            ),
            (
                "a file over a folder",
                vec![dir("d/"), file("d", b"x")],
                "d",
            ),
            (
                "a link over a folder an entry was in",
                vec![file("a/x", b"x"), symlink("a", "b")],
                "a",
            ),
            (
                "a file over a folder an entry was deep in",
                vec![file("a/b/x", b"x"), file("a/b", b"y")],
                "a/b",
            ),
        ] {
            assert_eq!(normalize(&tar_of(&entries)), escapes(name), "{case}");
        }
        // A file again, and a folder again, are no change of kind.
        let tar = tar_of(&[file("f", b"1"), file("f", b"2"), dir("d"), dir("d/")]);
        assert_eq!(normalize(&tar).map(|n| n.files), Ok(2));
    }

    #[test]
    fn hard_links_devices_and_fifos_are_refused() {
        let mut sparse = Header::new_gnu();
        sparse.set_entry_type(EntryType::GNUSparse);
        sparse.set_path("n").unwrap();
        sparse.set_size(0);
        sparse.as_gnu_mut().unwrap().set_real_size(0);
        sparse.set_cksum();
        let kind = |kind| raw(b"n", kind, b"", b"f");
        for (entry, name) in [
            (kind(EntryType::Link), "hard link"),
            (kind(EntryType::Char), "character device"),
            (kind(EntryType::Block), "block device"),
            (kind(EntryType::Fifo), "FIFO"),
            (sparse.as_bytes().to_vec(), "sparse file"),
            (kind(EntryType::new(b'V')), "type 'V' entry"),
        ] {
            let tar = tar_of(&[file("f", b"x"), entry]);
            let refused = ArchiveError::NotAllowed {
                path: "n".into(),
                kind: name.into(),
            };
            assert_eq!(normalize(&tar), Err(refused), "{name}");
        }
    }

    #[test]
    fn over_20000_entries_names_the_cap() {
        let entries: Vec<_> = (0..20_001).map(|i| file(&format!("f{i}"), b"")).collect();
        let at_cap = normalize(&tar_of(&entries[..20_000])).unwrap();
        assert_eq!((at_cap.files, at_cap.bytes), (20_000, 0));
        let e = normalize(&tar_of(&entries)).unwrap_err();
        assert_eq!(e, ArchiveError::OverEntries);
        assert_eq!(e.to_string(), "the archive has over 20000 entries, the cap");
    }

    #[test]
    fn over_256_mib_of_file_bytes_names_the_cap() {
        // Only the header: the size is checked before any data is read.
        let mut h = Header::new_gnu();
        h.set_path("big").unwrap();
        h.set_size(ARCHIVE_CAP_BYTES + 1);
        h.set_cksum();
        let tar = [&file("small", b"x")[..], h.as_bytes()].concat();
        let e = normalize(&tar).unwrap_err();
        assert_eq!(e, ArchiveError::OverBytes);
        assert_eq!(
            e.to_string(),
            "the archive has over 268435456 bytes, the cap"
        );
    }

    #[test]
    fn modes_become_0644_and_0755() {
        let tar = tar_of(&[
            dir("./d/"),
            file("d/f", b"hi"),
            file("e//./g", b"there"),
            symlink("l", "d/f"),
        ]);
        let n = normalize(&tar).unwrap();
        assert_eq!((n.files, n.bytes), (2, 7));
        let s = |name: &str, kind, mode, link: Option<&str>, data: &[u8]| Seen {
            name: name.into(),
            kind,
            mode,
            owner: (0, 0),
            mtime: MTIME,
            link: link.map(str::to_string),
            data: data.to_vec(),
        };
        let want = vec![
            s("d", EntryType::Directory, 0o755, None, b""),
            s("d/f", EntryType::Regular, 0o644, None, b"hi"),
            s("e/g", EntryType::Regular, 0o644, None, b"there"),
            s("l", EntryType::Symlink, 0o777, Some("d/f"), b""),
        ];
        assert_eq!(seen(&n.tar), want);
    }

    #[test]
    fn the_root_folder_entry_is_left_out_and_a_long_name_is_kept() {
        let long = format!("{}/f", "x".repeat(150));
        let mut long_entry = raw(
            b"././@LongLink",
            EntryType::GNULongName,
            long.as_bytes(),
            b"",
        );
        long_entry.extend(file("cut", b"long"));
        let tar = tar_of(&[dir("./"), dir("."), long_entry]);
        let n = normalize(&tar).unwrap();
        let names: Vec<_> = seen(&n.tar).into_iter().map(|s| (s.name, s.data)).collect();
        assert_eq!(names, [(long, b"long".to_vec())]);
    }

    #[test]
    fn a_name_with_a_nul_byte_or_a_file_at_the_root_is_malformed() {
        let mut nul = raw(b"././@LongLink", EntryType::GNULongName, b"..\0/x", b"");
        nul.extend(file("cut", b"x"));
        let e = normalize(&tar_of(&[nul])).unwrap_err();
        assert!(
            matches!(&e, ArchiveError::Malformed(why) if why.contains("NUL")),
            "{e:?}"
        );
        for root in [file(".", b"x"), symlink("./", "x")] {
            let e = normalize(&tar_of(&[root])).unwrap_err();
            assert!(matches!(e, ArchiveError::Malformed(_)), "{e:?}");
        }
        let e = normalize(&tar_of(&[symlink("l", "")])).unwrap_err();
        assert!(matches!(e, ArchiveError::Malformed(_)), "{e:?}");
    }

    #[test]
    fn a_pax_global_header_is_skipped() {
        // As `git archive` writes one first.
        let global = raw(
            b"pax_global_header",
            EntryType::XGlobalHeader,
            b"52 comment=0123456789012345678901234567890123456789\n",
            b"",
        );
        let n = normalize(&tar_of(&[global, file("f", b"x")])).unwrap();
        let names: Vec<_> = seen(&n.tar).into_iter().map(|s| s.name).collect();
        assert_eq!(names, ["f"]);
        assert_eq!((n.files, n.bytes), (1, 1));
    }

    #[test]
    fn contents_counts_every_entry_and_the_file_bytes() {
        let tar = tar_of(&[
            dir("./"),
            file("a", b"12"),
            file("b", b"345"),
            symlink("l", "/etc"),
            raw(b"h", EntryType::Link, b"", b"a"),
            raw(b"p", EntryType::Fifo, b"", b""),
        ]);
        let c = contents(&tar).unwrap();
        assert_eq!(
            c,
            Contents {
                entries: 6,
                bytes: 5
            }
        );
        let many: Vec<_> = (0..20_001).map(|i| dir(&format!("d{i}"))).collect();
        assert_eq!(contents(&tar_of(&many)), Err(ArchiveError::OverEntries));
        let mut big = Header::new_gnu();
        big.set_path("big").unwrap();
        big.set_size(ARCHIVE_CAP_BYTES + 1);
        big.set_cksum();
        assert_eq!(contents(big.as_bytes()), Err(ArchiveError::OverBytes));
        let text = [b"not a tar\n".repeat(60), vec![0; 1024]].concat();
        assert!(matches!(contents(&text), Err(ArchiveError::Malformed(_))));
    }

    #[test]
    fn files_counts_what_normalize_counted() {
        let tar = tar_of(&[
            dir("d/"),
            file("d/a", b"12"),
            file("b", b"345"),
            symlink("l", "b"),
        ]);
        let n = normalize(&tar).unwrap();
        assert_eq!((n.files, n.bytes), (2, 5));
        assert_eq!(files(&n.tar), Ok((2, 5)));
    }

    #[test]
    fn bad_bytes_never_panic() {
        let long = format!("{}/f", "y".repeat(300));
        let mut long_entry = raw(
            b"././@LongLink",
            EntryType::GNULongName,
            long.as_bytes(),
            b"",
        );
        long_entry.extend(file("cut", b"data"));
        let good = tar_of(&[
            dir("d"),
            file("d/f", &[7; 1500]),
            symlink("l", "d"),
            long_entry,
        ]);
        let mut cases: Vec<Vec<u8>> = (0..good.len())
            .step_by(37)
            .map(|n| good[..n].to_vec())
            .collect();
        let mut seed = 0x9e37_79b9_7f4a_7c15_u64;
        let mut next = || {
            seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            seed >> 33
        };
        for _ in 0..3000 {
            let mut bad = good.clone();
            for _ in 0..1 + next() % 4 {
                let at = usize::try_from(next()).unwrap() % bad.len();
                bad[at] = u8::try_from(next() % 256).unwrap();
            }
            cases.push(bad);
        }
        for n in [1, 511, 512, 513, 4096] {
            cases.push(
                (0..n)
                    .map(|_| u8::try_from(next() % 256).unwrap())
                    .collect(),
            );
        }
        for case in &cases {
            let _ = normalize(case);
            let _ = contents(case);
        }
    }

    #[test]
    fn a_relative_path_is_from_the_users_home() {
        assert_eq!(guest_path("proj").as_deref(), Ok("/home/user/proj"));
        assert_eq!(
            guest_path("proj/out/").as_deref(),
            Ok("/home/user/proj/out/")
        );
        assert_eq!(guest_path("/root/x").as_deref(), Ok("/root/x"));
        assert!(guest_path("").is_err());
        assert!(guest_path("a\0b").is_err());
    }

    #[test]
    fn paths_are_single_quoted_in_the_scripts() {
        assert_eq!(quote("it's"), r"'it'\''s'");
        assert_eq!(quote(""), "''");
        let parts = [
            "/var/tmp/.kw-archive-00/part-0000".to_string(),
            "/var/tmp/.kw-archive-00/part-0001".to_string(),
        ];
        let unpack = unpack_script(&parts, "/home/user/it's");
        let want = "trap - EXIT\n\
            mkdir -p -- '/home/user/it'\\''s' && \
            cat -- '/var/tmp/.kw-archive-00/part-0000' '/var/tmp/.kw-archive-00/part-0001' | \
            tar -x -o -f - -C '/home/user/it'\\''s'";
        assert_eq!(unpack, want);
        let pack = pack_script("/home/user/a'b/-f/");
        let want = "trap - EXIT\n\
            if [ -d '/home/user/a'\\''b/-f/' ]; then exec tar -c -f - -C '/home/user/a'\\''b/-f/' .; fi\n\
            if [ -e '/home/user/a'\\''b/-f/' ] || [ -h '/home/user/a'\\''b/-f/' ]; then \
            exec tar -c -f - -C '/home/user/a'\\''b' -- '-f'; fi\n\
            exit 66";
        assert_eq!(pack, want);
        assert!(pack_script("/x").contains("-C '/' -- 'x'"));
        let mkdir = mkdir_script("/var/tmp/.kw-archive-00");
        let want =
            "trap - EXIT\nmkdir -p /var/tmp && exec mkdir -m 0755 -- '/var/tmp/.kw-archive-00'";
        assert_eq!(mkdir, want);
    }

    #[test]
    fn a_failed_command_says_its_stderr_or_how_it_ended() {
        assert_eq!(
            failure(b"  tar: short read\n", Exit::Status(1)),
            "tar: short read"
        );
        assert_eq!(failure(b"", Exit::Status(2)), "exit status 2");
        assert_eq!(failure(b"\n", Exit::Signal(9)), "signal 9");
        assert_eq!(failure(b"", Exit::Interrupted), "interrupted");
    }
}
