// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The release: which one a run uses, and its distro images and kernel, downloaded once into
//! Node's cache and checked against the release's indexes.

use std::ffi::CString;
use std::fs::{File, OpenOptions};
use std::io::{Read, Write};
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::{MetadataExt, OpenOptionsExt};
use std::path::{Path, PathBuf};

use serde_json::Value;
use sha2::{Digest, Sha256};

use crate::engine;
use crate::http::{self, HttpConfig};
use crate::images::is_name;
use crate::tmpfile::{self, Temp, suffixed};

/// Upstream's releases.
pub(crate) const RELEASES: &str = "https://github.com/pithings/unkernel/releases";

/// Where the release is: what `release` reads instead of the environment.
#[derive(Clone)]
pub(crate) struct Lookup {
    /// The source checkout, if it is one; the CLI's current directory.
    pub cwd: PathBuf,
    /// `UNKERNEL_RELEASE_URL`: a folder with `page.json`, `distros.json` and their files.
    pub release_url: Option<String>,
    /// The tag a release build was made for (`UNKERNEL_RELEASE_TAG` at build time).
    pub build_tag: Option<String>,
    /// The download cache, Node's; None: there is no home.
    pub cache: Option<PathBuf>,
    /// `<tmp>/unkernel-cache-<euid>`: the cache when `cache` is None or cannot be made, else
    /// read after it and written when this run cannot write it; None with `UNKERNEL_CACHE_DIR`.
    pub temp: Option<PathBuf>,
    /// The newest release's `page.json`.
    pub latest: String,
    /// Where each tag's folder is: `RELEASES/download/`.
    pub downloads: String,
    pub http: HttpConfig,
}

impl Lookup {
    /// The CLI's lookup: the current directory, the environment, the build's tag.
    pub(crate) fn from_env() -> Lookup {
        let cwd = std::env::current_dir().unwrap_or_default();
        let (cache, temp) = cache_roots(|k| std::env::var(k).ok(), &cwd, &std::env::temp_dir());
        Lookup {
            cache,
            temp,
            release_url: std::env::var("UNKERNEL_RELEASE_URL")
                .ok()
                .filter(|u| !u.is_empty()),
            build_tag: option_env!("UNKERNEL_RELEASE_TAG")
                .filter(|t| !t.is_empty())
                .map(String::from),
            latest: format!("{RELEASES}/latest/download/page.json"),
            downloads: format!("{RELEASES}/download/"),
            http: HttpConfig::default(),
            cwd,
        }
    }
}

/// Node's cache folders (js/node/distro-fetch.ts:105-122): `UNKERNEL_CACHE_DIR` (a relative one
/// against `cwd`, as `path.resolve`) alone; else `$XDG_CACHE_HOME/unkernel` (absolute only) or
/// `$HOME/.cache/unkernel`, and `<tmp>/unkernel-cache-<euid>` (`/tmp` when `tmp` is not
/// absolute, as an empty `TMPDIR` gives). An empty variable is not set.
pub(crate) fn cache_roots(
    env: impl Fn(&str) -> Option<String>,
    cwd: &Path,
    tmp: &Path,
) -> (Option<PathBuf>, Option<PathBuf>) {
    let var = |k: &str| env(k).filter(|v| !v.is_empty()).map(PathBuf::from);
    if let Some(d) = var("UNKERNEL_CACHE_DIR") {
        return (Some(cwd.join(d)), None);
    }
    let abs = |p: &PathBuf| p.is_absolute();
    let home = match var("XDG_CACHE_HOME").filter(abs) {
        Some(x) => Some(x.join("unkernel")),
        None => var("HOME").filter(abs).map(|h| h.join(".cache/unkernel")),
    };
    let tmp = if tmp.is_absolute() {
        tmp
    } else {
        Path::new("/tmp")
    };
    let temp = tmp.join(format!("unkernel-cache-{}", engine::euid()));
    (home, Some(temp))
}

pub(crate) fn hex(b: &[u8]) -> String {
    b.iter().map(|b| format!("{b:02x}")).collect()
}

/// `u` with its trailing slashes made one.
fn one_slash(u: &str) -> String {
    format!("{}/", u.trim_end_matches('/'))
}

/// Node's cache tag of a release URL: `url-` and the first 12 hex digits of the SHA-256 of
/// the URL with one trailing slash.
pub(crate) fn url_tag(base: &str) -> String {
    format!("url-{}", &hex(&Sha256::digest(one_slash(base)))[..12])
}

/// A release tag, `^v[0-9A-Za-z._-]+$`: a plain folder name.
fn is_tag(t: &str) -> bool {
    let rest = t.strip_prefix('v').unwrap_or_default();
    !rest.is_empty()
        && rest
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b"._-".contains(&b))
}

/// A release: its tag, the URL of its folder (ending in `/`) and its cache folders.
#[derive(Debug, PartialEq)]
pub(crate) struct Release {
    pub tag: String,
    pub base: String,
    /// Its folder in the cache that is read first; missing when that cache cannot be written.
    pub dir: PathBuf,
    /// `l.temp` after a home cache: its folder there is read after `dir`, and written when this
    /// run cannot write `dir`.
    pub spare: Option<PathBuf>,
    /// The `<cache>/latest` that the tag was read from.
    pub latest: Option<PathBuf>,
}

impl Release {
    /// The folders that may hold its files, in the order they are read.
    fn dirs(&self) -> Vec<PathBuf> {
        let spare = self.spare.as_deref().filter(|t| temp_is_ours(t, false));
        let spare = spare.map(|t| t.join(&self.tag));
        let spare = spare.filter(|d| engine::dir_is_safe(d));
        std::iter::once(self.dir.clone()).chain(spare).collect()
    }

    /// The folder this run keeps its downloads in: `dir` when it can write there, else the
    /// spare's.
    fn keeps_in(&self) -> PathBuf {
        match &self.spare {
            Some(t) if !writable(&self.dir) => t.join(&self.tag),
            _ => self.dir.clone(),
        }
    }
}

/// Makes `dir` (0700) when it is missing; one that others could change is refused.
pub(crate) fn safe_dir(dir: &Path) -> Result<(), String> {
    engine::make_cache_dir(dir);
    if engine::dir_is_safe(dir) {
        return Ok(());
    }
    Err(format!(
        "the download folder {} is missing, a symlink, not ours, or writable by others",
        dir.display()
    ))
}

/// The temporary folder `dir` (made first when `make`) is a real directory of ours that the
/// group and others cannot write: shared with other users, so root's is not taken either.
fn temp_is_ours(dir: &Path, make: bool) -> bool {
    if make {
        engine::make_cache_dir(dir);
    }
    let ours = std::fs::symlink_metadata(dir).is_ok_and(|m| m.uid() == engine::euid());
    ours && engine::dir_is_safe(dir)
}

/// This run can make files in `dir`, by its effective ids as `access(2)` checks them; not on a
/// read-only file system (js/node/distro-fetch.ts:124-135).
fn writable(dir: &Path) -> bool {
    let Ok(path) = CString::new(dir.as_os_str().as_bytes()) else {
        return false;
    };
    let mode = libc::W_OK | libc::X_OK;
    // SAFETY: `path` is a NUL-terminated string that lives through the call.
    unsafe { libc::faccessat(libc::AT_FDCWD, path.as_ptr(), mode, libc::AT_EACCESS) == 0 }
}

/// No folder can take a download: names `l.cache` and `l.temp`.
fn no_folder(l: &Lookup) -> String {
    let tried: Vec<String> = [&l.cache, &l.temp]
        .into_iter()
        .flatten()
        .map(|p| p.display().to_string())
        .collect();
    format!(
        "no folder for the downloads (tried {}): missing and cannot be made, cannot be written, a symlink, not ours, or writable by others; set UNKERNEL_CACHE_DIR",
        tried.join(" and ")
    )
}

/// The cache that is read first, and the temporary folder after it (js/node/distro-fetch.ts:
/// 105-135): `l.cache`, made when missing, with `l.temp`; else, when there is none or it is
/// missing and cannot be made, `l.temp` alone, made ours. A cache that is there but refused
/// ends the run.
fn roots(l: &Lookup) -> Result<(PathBuf, Option<PathBuf>), String> {
    if let Some(c) = &l.cache {
        match safe_dir(c) {
            Ok(()) => return Ok((c.clone(), l.temp.clone())),
            Err(e) if l.temp.is_none() || std::fs::symlink_metadata(c).is_ok() => return Err(e),
            Err(_) => {}
        }
    }
    let Some(temp) = &l.temp else {
        return Err(
            "no folder for the downloads: set UNKERNEL_CACHE_DIR, XDG_CACHE_HOME or HOME".into(),
        );
    };
    if temp_is_ours(temp, true) {
        return Ok((temp.clone(), None));
    }
    Err(no_folder(l))
}

/// The folder of the release that this run writes (`Release::keeps_in`), made; the spare's
/// only once the spare is known to be ours. None that can be written: the error names both.
fn writer(l: &Lookup, r: &Release) -> Result<PathBuf, String> {
    let d = r.keeps_in();
    let ours = match &r.spare {
        Some(t) if d != r.dir => temp_is_ours(t, true) && safe_dir(&d).is_ok(),
        _ => true,
    };
    if ours && writable(&d) {
        return Ok(d);
    }
    Err(no_folder(l))
}

/// Writes `file` whole through a temporary file and a rename. A failure is one log line: the
/// run has the bytes, and a later one reads them again.
fn keep(file: &Path, bytes: &[u8], log: &dyn Fn(&str)) {
    if let Err(e) = engine::store(file, bytes, 0o600) {
        log(&format!("[host] cannot write {}: {e}", file.display()));
    }
}

/// `GET url`; a status other than 2xx is `Fetch::Status`.
fn get(agent: &ureq::Agent, url: &str) -> Result<ureq::http::Response<ureq::Body>, Fetch> {
    let resp = agent
        .get(url)
        .call()
        .map_err(|e| Fetch::Net(e.to_string()))?;
    let status = resp.status();
    if !status.is_success() {
        let reason = status.canonical_reason().unwrap_or_default();
        let why = format!("GET {url}: {} {reason}", status.as_u16());
        return Err(Fetch::Status(why.trim_end().into(), Some(status.as_u16())));
    }
    Ok(resp)
}

/// Why a fetch failed: the network (Node's `offline`), or the server's answer (with its
/// status, when that was not 2xx).
enum Fetch {
    Net(String),
    Status(String, Option<u16>),
}

/// An index file is small; a server that sends more is wrong.
const INDEX_LIMIT: u64 = 1 << 20;

/// The body of a small file at `url`.
fn get_small(agent: &ureq::Agent, url: &str) -> Result<Vec<u8>, Fetch> {
    get(agent, url)?
        .into_body()
        .into_with_config()
        .limit(INDEX_LIMIT)
        .read_to_vec()
        .map_err(|e| match e {
            ureq::Error::BodyExceedsLimit(_) => {
                Fetch::Status(format!("{url} is over 1 MiB, too large for an index"), None)
            }
            e => Fetch::Net(e.to_string()),
        })
}

/// The tag in `<cache>/latest`; None when there is no such file.
fn read_latest(cache: &Path) -> Result<Option<String>, String> {
    let file = cache.join("latest");
    if std::fs::symlink_metadata(&file).is_err() {
        return Ok(None);
    }
    let text = engine::file_is_safe(&file)
        .then(|| std::fs::read_to_string(&file).ok())
        .flatten();
    match text.as_deref().map(str::trim) {
        Some(t) if is_tag(t) => Ok(Some(t.to_string())),
        _ => Err(format!(
            "{} holds no release tag, or is not a file of ours: remove it to look up the newest release again",
            file.display()
        )),
    }
}

/// The newest release's tag and `page.json` (js/node/distro-fetch.ts has no such step).
fn fetch_latest(
    l: &Lookup,
    cache: &Path,
    spare: Option<&Path>,
) -> Result<(String, Vec<u8>), String> {
    let url = &l.latest;
    // The tag is not known yet, so the rule of `Release::keeps_in` is named, not applied.
    let mut kept = cache.join("latest").display().to_string();
    if let Some(t) = spare {
        kept += &format!(
            ", or in {} when it cannot write the release's folder in {}",
            t.join("latest").display(),
            cache.display()
        );
    }
    let body = get_small(&http::agent(&l.http), url).map_err(|e| match e {
        Fetch::Status(m, _) => m,
        Fetch::Net(m) => format!(
            "cannot read {url}: {m}; unkernel looks up its newest release there once and keeps the tag in {kept}; connect to the network and try again, or set UNKERNEL_RELEASE_URL"
        ),
    })?;
    let tag = serde_json::from_slice::<Value>(&body)
        .ok()
        .and_then(|v| {
            v.get("tag")?
                .as_str()
                .filter(|t| is_tag(t))
                .map(String::from)
        })
        .ok_or_else(|| format!("{url} has no release tag (v...)"))?;
    Ok((tag, body))
}

/// The tag in `<cache>/latest`, else in the spare's when that is ours: the tag and its file.
fn kept_latest(cache: &Path, spare: Option<&Path>) -> Result<Option<(String, PathBuf)>, String> {
    let spare = spare.filter(|t| temp_is_ours(t, false));
    for root in std::iter::once(cache).chain(spare) {
        if let Some(t) = read_latest(root)? {
            return Ok(Some((t, root.join("latest"))));
        }
    }
    Ok(None)
}

/// The release of this run (design 5.5): `release_url`, else the build's tag, else the tag in
/// `<cache>/latest` (or the spare's), else the newest release's, which is kept where the run
/// writes when it can. Logs the tag.
pub(crate) fn release(l: &Lookup, log: &dyn Fn(&str)) -> Result<Release, String> {
    let (cache, spare) = roots(l)?;
    let (mut page, mut latest) = (None, None);
    let (tag, base) = match (&l.release_url, &l.build_tag) {
        (Some(u), _) => (url_tag(u), one_slash(u)),
        (None, built) => {
            let tag = match built {
                Some(t) => t.clone(),
                None => match kept_latest(&cache, spare.as_deref())? {
                    Some((t, file)) => {
                        latest = Some(file);
                        t
                    }
                    None => {
                        let (t, body) = fetch_latest(l, &cache, spare.as_deref())?;
                        page = Some(body);
                        t
                    }
                },
            };
            if !is_tag(&tag) {
                return Err(format!("the build's release tag {tag:?} is not one (v...)"));
            }
            let base = format!("{}{tag}/", l.downloads);
            (tag, base)
        }
    };
    let dir = cache.join(&tag);
    // One that cannot be made in a cache this run cannot write is not there to read.
    if let Err(e) = safe_dir(&dir)
        && std::fs::symlink_metadata(&dir).is_ok()
    {
        return Err(e);
    }
    let r = Release {
        tag,
        base,
        dir,
        spare,
        latest,
    };
    if let Some(body) = page {
        // Best effort: without them a later run looks the tag up again.
        match writer(l, &r) {
            Ok(w) => {
                keep(&w.join(PAGE), &body, log);
                if let Some(root) = w.parent() {
                    keep(&root.join("latest"), format!("{}\n", r.tag).as_bytes(), log);
                }
            }
            Err(e) => log(&format!("[host] cannot write {PAGE} and latest: {e}")),
        }
    }
    log(&format!("[host] release {} ({})", r.tag, r.base));
    Ok(r)
}

const DISTROS: &str = "distros.json";
const PAGE: &str = "page.json";
/// The tag of a download's part file, `FILE.part-<pid>-<nonce>`.
pub(crate) const PART: &str = ".part-";

/// A file that an index lists.
pub(crate) struct Entry {
    pub(crate) file: String,
    pub(crate) size: u64,
    pub(crate) sha256: String,
}

/// `Number.MAX_SAFE_INTEGER`.
const MAX_SAFE: u64 = (1 << 53) - 1;

/// `{file, size, sha256}` with a file name that `file_ok` takes.
fn entry_of(v: &Value, file_ok: fn(&str) -> bool) -> Option<Entry> {
    let file = v.get("file")?.as_str().filter(|f| file_ok(f))?;
    let size = v.get("size")?.as_u64().filter(|&n| n <= MAX_SAFE)?;
    let sha256 = v.get("sha256")?.as_str().filter(|h| {
        h.len() == 64
            && h.bytes()
                .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
    })?;
    Some(Entry {
        file: file.into(),
        size,
        sha256: sha256.into(),
    })
}

/// `[a-z0-9]+\.(erofs|ext4)`.
fn is_image_file(f: &str) -> bool {
    f.split_once('.')
        .is_some_and(|(n, ext)| is_name(n) && (ext == "erofs" || ext == "ext4"))
}

/// `[a-z0-9-]+\.wasm`.
fn is_kernel_file(f: &str) -> bool {
    f.strip_suffix(".wasm").is_some_and(|n| {
        !n.is_empty()
            && n.bytes()
                .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'-')
    })
}

/// The entries of the index `index` by name: a `distros.json` as Node's `checkIndex`
/// (js/node/distro-fetch.ts:110-117), or the `kernel` of a `page.json`. None: not such an index.
fn entries(index: &str, text: &[u8]) -> Option<Vec<(String, Entry)>> {
    let v: Value = serde_json::from_slice(text).ok()?;
    if index == PAGE {
        return Some(vec![(
            "kernel".into(),
            entry_of(v.get("kernel")?, is_kernel_file)?,
        )]);
    }
    let named = |d: &Value| {
        let name = d.get("name")?.as_str().filter(|n| is_name(n))?;
        Some((name.to_string(), entry_of(d, is_image_file)?))
    };
    v.get("distros")?.as_array()?.iter().map(named).collect()
}

/// A regular file of ours that only we can write, of `size` bytes.
fn whole(file: &Path, size: u64) -> bool {
    engine::file_is_safe(file) && std::fs::metadata(file).is_ok_and(|m| m.len() == size)
}

/// Node's record of a check beside a cached file, `FILE.verified`
/// (js/node/distro-fetch.ts:172-200).
const VERIFIED: &str = ".verified";

/// A file's mtime in ns as a decimal, as Node's `mtimeNs`.
fn mtime_ns(md: &std::fs::Metadata) -> String {
    (i128::from(md.mtime()) * 1_000_000_000 + i128::from(md.mtime_nsec())).to_string()
}

/// The record of an earlier check says that `file`, with the stats `md`, has the entry's SHA-256:
/// a record of ours that only we can write, with the entry's size and hash and `md`'s mtime.
fn recorded(file: &Path, md: &std::fs::Metadata, e: &Entry) -> bool {
    let rec = suffixed(file, VERIFIED);
    let text = engine::file_is_safe(&rec)
        .then(|| std::fs::read(&rec).ok())
        .flatten();
    let Some(v) = text.and_then(|t| serde_json::from_slice::<Value>(&t).ok()) else {
        return false;
    };
    v.get("size").and_then(Value::as_u64) == Some(e.size)
        && v.get("mtimeNs").and_then(Value::as_str) == Some(mtime_ns(md).as_str())
        && v.get("sha256").and_then(Value::as_str) == Some(e.sha256.as_str())
}

/// Records, in Node's format, that `file` with the stats `md` has the SHA-256 `sha256`. A failure
/// is not logged: the next run hashes again, and a cache of root's would log on every run.
pub(crate) fn record(file: &Path, md: &std::fs::Metadata, sha256: &str) {
    let (size, ns) = (md.len(), mtime_ns(md));
    let text = format!(r#"{{"size":{size},"mtimeNs":"{ns}","sha256":"{sha256}"}}"#);
    let _ = engine::store(&suffixed(file, VERIFIED), text.as_bytes(), 0o600);
}

/// What the cache holds under a file's name.
pub(crate) enum Cached {
    Missing,
    /// `whole`, and its SHA-256 is the entry's: by its record, else by a hash.
    Checked,
    /// Something else, with its inode.
    Failed(u64),
}

pub(crate) fn cache_state(file: &Path, e: &Entry) -> Cached {
    let Ok(md) = std::fs::symlink_metadata(file) else {
        return Cached::Missing;
    };
    let failed = Cached::Failed(md.ino());
    if !whole(file, e.size) {
        return failed;
    }
    if recorded(file, &md, e) {
        return Cached::Checked;
    }
    // The bytes hashed are those of the file that was looked at.
    let open = OpenOptions::new()
        .read(true)
        .custom_flags(libc::O_NOFOLLOW)
        .open(file);
    let Ok(f) = open else {
        return failed;
    };
    let same = f
        .metadata()
        .is_ok_and(|m| (m.dev(), m.ino()) == (md.dev(), md.ino()));
    if same && sha256_of(f).is_some_and(|h| h == e.sha256) {
        // The stats from before the hash: a file changed meanwhile fails the record next time.
        record(file, &md, &e.sha256);
        Cached::Checked
    } else {
        failed
    }
}

/// Removes `file` while it is still the inode `ino`, not a file another host has put there since.
pub(crate) fn remove_if_still(file: &Path, ino: u64) {
    if std::fs::symlink_metadata(file).is_ok_and(|m| m.ino() == ino) {
        let _ = std::fs::remove_file(file);
    }
}

pub(crate) fn sha256_of(mut f: File) -> Option<String> {
    let mut h = Sha256::new();
    std::io::copy(&mut f, &mut h).ok()?;
    Some(hex(&h.finalize()))
}

/// Node's `offlineHelp` (js/node/distro-fetch.ts:143-144); for the kernel, its own words.
fn offline_help(index: &str, r: &Release) -> String {
    let (what, it, instead) = if index == PAGE {
        ("the default kernel", "it", "pass --kernel FILE")
    } else {
        ("distro images", "them", "use an image file you have")
    };
    format!(
        "unkernel downloads {what} on first use from {} and keeps {it} in {}; connect to the network and try again, or {instead}",
        r.base,
        r.keeps_in().display()
    )
}

/// The index `index` kept in `dir`, when it is a file of ours or root's.
fn kept_index(dir: &Path, index: &str) -> Option<Vec<u8>> {
    let kept = dir.join(index);
    engine::file_is_safe(&kept)
        .then(|| std::fs::read(&kept).ok())
        .flatten()
}

/// Keeps the index `text` in `dir`. An unchanged one is not written again: a cache of root's
/// then logs nothing.
fn keep_index(dir: &Path, index: &str, text: &[u8], log: &dyn Fn(&str)) {
    if kept_index(dir, index).as_deref() != Some(text) {
        keep(&dir.join(index), text, log);
    }
}

/// The file `name` of the index `index` in the release, from the first of its folders that
/// has it checked: for a versioned release, by the folder's cached index; else by the index
/// from the release (the first cached one when that fails, as Node). Else it is downloaded
/// where the run writes. The index is kept beside the file.
fn release_file(
    l: &Lookup,
    r: &Release,
    index: &str,
    name: &str,
    log: &dyn Fn(&str),
) -> Result<PathBuf, String> {
    let dirs = r.dirs();
    let cached = |d: &PathBuf| kept_index(d, index).and_then(|t| entries(index, &t));
    let find = |list: &[(String, Entry)]| list.iter().position(|(n, _)| n == name);
    // A versioned release never changes; a URL release can, so its index is read on every run.
    if l.release_url.is_none() {
        for d in &dirs {
            if let Some(list) = cached(d)
                && let Some(i) = find(&list)
            {
                let file = d.join(&list[i].1.file);
                if matches!(cache_state(&file, &list[i].1), Cached::Checked) {
                    // A download that was killed leaves a part even when another run has the file.
                    tmpfile::remove_leftovers(&file, PART);
                    return Ok(file);
                }
            }
        }
    }
    let agent = http::agent(&l.http);
    let url = format!("{}{index}", r.base);
    let help = offline_help(index, r);
    let fresh = get_small(&agent, &url).and_then(|text| {
        let list = entries(index, &text)
            .ok_or_else(|| Fetch::Status(format!("{url} is not a {index} index"), None))?;
        Ok((list, text))
    });
    let (list, text) = match (fresh, dirs.iter().find_map(cached)) {
        (Ok((list, text)), _) => (list, Some(text)),
        (Err(_), Some(list)) => (list, None),
        (Err(Fetch::Status(m, code)), None) => {
            let what = if index == PAGE {
                "default kernel"
            } else {
                "distro images"
            };
            let again = match (&r.latest, code) {
                (Some(f), Some(404)) => format!(
                    "; its tag {} is from {}: remove that file to look up the newest release again",
                    r.tag,
                    f.display()
                ),
                _ => String::new(),
            };
            return Err(format!(
                "{m}: no {what} for this release at {}{again}",
                r.base
            ));
        }
        (Err(Fetch::Net(m)), None) => return Err(format!("cannot read {url}: {m}; {help}")),
    };
    let Some(i) = find(&list) else {
        let has: Vec<&str> = list.iter().map(|(n, _)| n.as_str()).collect();
        let has = if has.is_empty() {
            "none".into()
        } else {
            has.join(", ")
        };
        return Err(format!("no distro \"{name}\" in {url} (it has: {has})"));
    };
    let e = &list[i].1;
    for d in &dirs {
        let file = d.join(&e.file);
        match cache_state(&file, e) {
            Cached::Checked => {
                if let Some(t) = &text {
                    keep_index(d, index, t, log);
                }
                tmpfile::remove_leftovers(&file, PART);
                return Ok(file);
            }
            Cached::Missing => {}
            // Removed before the download, so that no run takes it from the cache meanwhile;
            // not when another host has put its checked one there since.
            Cached::Failed(ino) => remove_if_still(&file, ino),
        }
    }
    let w = writer(l, r)?;
    if let Some(t) = &text {
        keep_index(&w, index, t, log);
    }
    let file = w.join(&e.file);
    let url = format!("{}{}", r.base, e.file);
    let got = download(&agent, &url, &file, e, index, &help)?;
    log(&format!(
        "[host] downloaded {url} ({got} bytes) to {}",
        file.display()
    ));
    Ok(file)
}

/// Streams `url` to a part file of its own (`FILE.part-<pid>-<nonce>`, see `tmpfile`), hashing
/// it, renames it to `file` when its size and SHA-256 are the entry's and records the check
/// (js/node/distro-fetch.ts:293-330). Returns the bytes.
pub(crate) fn download(
    agent: &ureq::Agent,
    url: &str,
    file: &Path,
    e: &Entry,
    index: &str,
    help: &str,
) -> Result<u64, String> {
    let resp = get(agent, url).map_err(|f| match f {
        Fetch::Status(m, _) => m,
        Fetch::Net(m) => format!("cannot download {url}: {m}; {help}"),
    })?;
    let mut part = Temp::new(file, PART, 0o600)
        .map_err(|err| format!("cannot make the part file of {}: {err}", file.display()))?;
    let cannot = {
        let p = part.path().display().to_string();
        move |err: std::io::Error| format!("cannot write {p}: {err}")
    };
    let mut body = resp.into_body().into_reader();
    let (mut hash, mut got, mut buf) = (Sha256::new(), 0_u64, vec![0; 1 << 20]);
    let says = format!("{index} says {} bytes, {}", e.size, e.sha256);
    loop {
        let n = match body.read(&mut buf) {
            Ok(0) => break,
            Ok(n) => n,
            Err(err) if err.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(err) => {
                let mib = got as f64 / 1048576.0;
                return Err(format!(
                    "download of {url} broke off after {mib:.1} MiB: {err}; {help}"
                ));
            }
        };
        got += n as u64;
        if got > e.size {
            return Err(format!("{url}: got more than {} bytes, {says}", e.size));
        }
        hash.update(&buf[..n]);
        part.file().write_all(&buf[..n]).map_err(&cannot)?;
    }
    let sum = hex(&hash.finalize());
    if got != e.size || sum != e.sha256 {
        return Err(format!("{url}: got {got} bytes with SHA-256 {sum}, {says}"));
    }
    part.file().sync_all().map_err(&cannot)?;
    // The part's stats, which the rename keeps: another run may replace the renamed file first.
    let md = part.file().metadata().ok();
    part.rename(file)
        .map_err(|err| format!("cannot keep {}: {err}", file.display()))?;
    if let Some(md) = md {
        record(file, &md, &sum);
    }
    Ok(got)
}

/// The distro `name` of the release, as Node's `fetchDistro` (see `release_file`).
pub(crate) fn release_distro(
    l: &Lookup,
    r: &Release,
    name: &str,
    log: &dyn Fn(&str),
) -> Result<PathBuf, String> {
    release_file(l, r, DISTROS, name, log)
}

/// The release's kernel, `<tag>/unkernel-up.wasm`, checked against `page.json`'s `kernel`.
pub(crate) fn release_kernel(
    l: &Lookup,
    r: &Release,
    log: &dyn Fn(&str),
) -> Result<PathBuf, String> {
    release_file(l, r, PAGE, "kernel", log)
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::images::tests::logged;
    use crate::testdir::{NoWrites, TempDir, dead_pid, locked};
    use crate::testhttp::{Reply, Server, img};
    use serde_json::{Value, json};
    use sha2::{Digest, Sha256};
    use std::collections::HashMap;
    use std::fs;
    use std::os::unix::fs::{DirBuilderExt, FileExt, MetadataExt, PermissionsExt};
    use std::time::{Duration, SystemTime, UNIX_EPOCH};

    fn sha(b: &[u8]) -> String {
        hex(&Sha256::digest(b))
    }

    /// The index entry of `file` with the bytes `b`.
    fn listed(file: &str, b: &[u8]) -> Value {
        json!({ "file": file, "size": b.len(), "sha256": sha(b) })
    }

    const TAG: &str = "v9.9.9-test";

    fn image() -> Vec<u8> {
        img(300 << 10)
    }

    pub(crate) fn kernel() -> Vec<u8> {
        img(70 << 10).into_iter().rev().collect()
    }

    /// A release folder as `(NAME, bytes)`: alpine's `image` and the `kernel`, and the indexes
    /// that list them.
    pub(crate) fn release_folder(tag: &str, kernel: &[u8], image: &[u8]) -> Vec<(String, Vec<u8>)> {
        let mut alpine = listed("alpine.erofs", image);
        alpine["name"] = "alpine".into();
        let distros = json!({ "abi": 4, "distros": [alpine] });
        let page = json!({
            "tag": tag,
            "kernel": listed("unkernel-up.wasm", kernel),
            "distros": distros["distros"],
        });
        vec![
            ("page.json".into(), page.to_string().into_bytes()),
            ("distros.json".into(), distros.to_string().into_bytes()),
            ("alpine.erofs".into(), image.to_vec()),
            ("unkernel-up.wasm".into(), kernel.to_vec()),
        ]
    }

    fn release_files() -> Vec<(String, Vec<u8>)> {
        release_folder(TAG, &kernel(), &image())
    }

    /// A server of `release_files` after `change`.
    pub(crate) fn mirror(
        change: impl FnOnce(&mut Vec<(String, Vec<u8>)>),
        replies: &[(usize, Reply)],
    ) -> Server {
        let mut files = release_files();
        change(&mut files);
        Server::files(files, replies)
    }

    /// The bytes served as `name`.
    pub(crate) fn served<'a>(files: &'a mut [(String, Vec<u8>)], name: &str) -> &'a mut Vec<u8> {
        &mut files.iter_mut().find(|(n, _)| n == name).unwrap().1
    }

    /// The folder of `s` as a release URL.
    pub(crate) fn at(s: &Server) -> Option<String> {
        Some(format!("{}/", s.origin()))
    }

    /// A lookup from `dir`, which is no checkout, with the cache in it.
    pub(crate) fn lk(dir: &TempDir, url: Option<String>) -> Lookup {
        Lookup {
            cwd: dir.0.clone(),
            release_url: url,
            build_tag: None,
            cache: Some(dir.cache()),
            temp: None,
            latest: "http://127.0.0.1:1/page.json".into(),
            downloads: "http://127.0.0.1:1/download/".into(),
            http: HttpConfig::default(),
        }
    }

    /// The release of `l`, then `f` with it.
    fn with_release<T>(
        l: &Lookup,
        f: impl FnOnce(&Release, &dyn Fn(&str)) -> Result<T, String>,
    ) -> (Result<T, String>, Vec<String>) {
        logged(|log| release(l, log).and_then(|r| f(&r, log)))
    }

    /// The names in `dir`, sorted.
    pub(crate) fn names(dir: &Path) -> Vec<String> {
        let mut v: Vec<String> = fs::read_dir(dir)
            .unwrap()
            .map(|e| e.unwrap().file_name().into_string().unwrap())
            .collect();
        v.sort();
        v
    }

    pub(crate) fn paths(s: &Server) -> Vec<String> {
        s.log().into_iter().map(|e| e.path).collect()
    }

    #[test]
    fn url_tags_match_node() {
        assert_eq!(url_tag("https://example.com/r"), "url-975b17b69242");
        assert_eq!(url_tag("https://example.com/r//"), "url-975b17b69242");
        assert_eq!(url_tag("https://example.com/r/"), "url-975b17b69242");
    }

    /// A reader of the environment `vars`.
    fn env_of(vars: &[(&str, &str)]) -> impl Fn(&str) -> Option<String> + use<> {
        let m: HashMap<String, String> = vars
            .iter()
            .map(|(k, v)| (k.to_string(), v.to_string()))
            .collect();
        move |k| m.get(k).cloned()
    }

    /// `<tmp>/unkernel-cache-<euid>`.
    fn temp_in(tmp: &Path) -> PathBuf {
        tmp.join(format!("unkernel-cache-{}", engine::euid()))
    }

    #[test]
    fn cache_roots_order() {
        let root =
            |vars: &[(&str, &str)]| cache_roots(env_of(vars), Path::new("/c"), Path::new("/t"));
        let p = |s: &str| Some(PathBuf::from(s));
        let temp = Some(temp_in(Path::new("/t")));
        let all = [
            ("UNKERNEL_CACHE_DIR", "rel"),
            ("XDG_CACHE_HOME", "/x"),
            ("HOME", "/h"),
        ];
        assert_eq!(root(&all), (p("/c/rel"), None));
        assert_eq!(
            root(&[("UNKERNEL_CACHE_DIR", "/a"), ("HOME", "/h")]),
            (p("/a"), None)
        );
        assert_eq!(root(&all[1..]), (p("/x/unkernel"), temp.clone()));
        assert_eq!(root(&all[2..]), (p("/h/.cache/unkernel"), temp.clone()));
        // Empty is not set; a relative XDG_CACHE_HOME is ignored.
        let unset = [
            ("UNKERNEL_CACHE_DIR", ""),
            ("XDG_CACHE_HOME", "rel"),
            ("HOME", "/h"),
        ];
        assert_eq!(root(&unset), (p("/h/.cache/unkernel"), temp.clone()));
        assert_eq!(
            root(&[("XDG_CACHE_HOME", ""), ("HOME", "/h")]),
            (p("/h/.cache/unkernel"), temp.clone())
        );
        assert_eq!(root(&[("HOME", "")]), (None, temp.clone()));
        assert_eq!(root(&[]), (None, temp));
    }

    #[test]
    fn a_temp_dir_that_is_not_absolute_is_tmp() {
        // An empty or relative TMPDIR, as `std::env::temp_dir()` hands it on.
        for tmp in ["", "rel"] {
            let (_, temp) = cache_roots(env_of(&[]), Path::new("/c"), Path::new(tmp));
            assert_eq!(temp, Some(temp_in(Path::new("/tmp"))), "{tmp:?}");
        }
    }

    #[test]
    fn without_a_home_cache_the_temp_folder_is_used() {
        let (dir, s) = (TempDir::new(), mirror(|_| {}, &[]));
        let (home, tmp) = (dir.0.join("home"), dir.0.join("tmp"));
        fs::create_dir(&home).unwrap();
        fs::create_dir(&tmp).unwrap();
        // No .cache in it, and none can be made.
        let Some(_closed) = NoWrites::new(&home) else {
            return;
        };
        let home_var = home.display().to_string();
        let (cache, temp) = cache_roots(env_of(&[("HOME", &home_var)]), &dir.0, &tmp);
        assert_eq!(temp, Some(temp_in(&tmp)));
        let l = Lookup {
            cache,
            temp,
            ..lk(&dir, at(&s))
        };
        let tag = url_tag(&s.origin());
        let (r, lines) = with_release(&l, |r, log| {
            assert_eq!(r.dir, temp_in(&tmp).join(&tag));
            release_distro(&l, r, "alpine", log)
        });
        let file = temp_in(&tmp).join(&tag).join("alpine.erofs");
        assert_eq!(r, Ok(file.clone()));
        assert_eq!(fs::read(&file).unwrap(), image());
        assert_eq!(lines.len(), 2, "{lines:?}");
        let md = fs::symlink_metadata(temp_in(&tmp)).unwrap();
        assert!(md.is_dir() && md.mode() & 0o777 == 0o700, "{md:?}");
        assert_eq!(md.uid(), engine::euid());
        assert!(!home.join(".cache").exists());
    }

    #[test]
    fn a_temp_cache_that_is_a_symlink_or_group_writable_is_refused() {
        let (dir, s) = (TempDir::new(), mirror(|_| {}, &[]));
        // The home cache cannot be made: its path goes through a regular file.
        fs::write(dir.0.join("f"), "").unwrap();
        let home = dir.0.join("f/home/.cache/unkernel");
        let temp = temp_in(&dir.0);
        let l = Lookup {
            cache: Some(home.clone()),
            temp: Some(temp.clone()),
            ..lk(&dir, at(&s))
        };
        let want = format!(
            "no folder for the downloads (tried {} and {}): missing and cannot be made, cannot be written, a symlink, not ours, or writable by others; set UNKERNEL_CACHE_DIR",
            home.display(),
            temp.display()
        );
        fs::DirBuilder::new().mode(0o700).create(&temp).unwrap();
        fs::set_permissions(&temp, fs::Permissions::from_mode(0o770)).unwrap();
        let (r, lines) = logged(|log| release(&l, log));
        assert_eq!(r, Err(want.clone()));
        assert!(lines.is_empty(), "{lines:?}");
        assert!(names(&temp).is_empty());
        fs::remove_dir(&temp).unwrap();
        // A regular file of ours at its name.
        fs::write(&temp, "theirs").unwrap();
        let (r, lines) = logged(|log| release(&l, log));
        assert_eq!(r, Err(want.clone()));
        assert!(lines.is_empty(), "{lines:?}");
        assert_eq!(fs::read_to_string(&temp).unwrap(), "theirs");
        fs::remove_file(&temp).unwrap();
        let target = dir.0.join("target");
        fs::create_dir(&target).unwrap();
        std::os::unix::fs::symlink(&target, &temp).unwrap();
        let (r, lines) = logged(|log| release(&l, log));
        assert_eq!(r, Err(want));
        assert!(lines.is_empty(), "{lines:?}");
        assert!(names(&target).is_empty());
        assert_eq!(s.log(), []);
        // Without a home only the temporary folder is named.
        let l = Lookup { cache: None, ..l };
        let (r, _) = logged(|log| release(&l, log));
        let want = format!(
            "no folder for the downloads (tried {}): missing and cannot be made, cannot be written, a symlink, not ours, or writable by others; set UNKERNEL_CACHE_DIR",
            temp.display()
        );
        assert_eq!(r, Err(want));
    }

    #[test]
    fn unkernel_cache_dir_is_used_as_given() {
        let dir = TempDir::new();
        fs::write(dir.0.join("f"), "").unwrap();
        let tmp = dir.0.join("tmp");
        fs::create_dir(&tmp).unwrap();
        let (cache, temp) = cache_roots(env_of(&[("UNKERNEL_CACHE_DIR", "f/cache")]), &dir.0, &tmp);
        assert_eq!(temp, None);
        let l = Lookup {
            cache,
            temp,
            ..lk(&dir, None)
        };
        let want = format!(
            "the download folder {} is missing, a symlink, not ours, or writable by others",
            dir.0.join("f/cache").display()
        );
        assert_eq!(logged(|log| release(&l, log)).0, Err(want));
        assert!(names(&tmp).is_empty());
    }

    #[test]
    fn an_existing_home_cache_that_is_refused_is_not_replaced() {
        let dir = TempDir::new();
        let temp = temp_in(&dir.0);
        let l = Lookup {
            temp: Some(temp.clone()),
            ..lk(&dir, None)
        };
        let want = format!(
            "the download folder {} is missing, a symlink, not ours, or writable by others",
            dir.cache().display()
        );
        fs::set_permissions(dir.cache(), fs::Permissions::from_mode(0o777)).unwrap();
        assert_eq!(logged(|log| release(&l, log)).0, Err(want.clone()));
        assert!(!temp.exists());
        // A symlink to a folder of ours, too.
        let other = TempDir::new();
        fs::remove_dir(dir.cache()).unwrap();
        std::os::unix::fs::symlink(&other.0, dir.cache()).unwrap();
        assert_eq!(logged(|log| release(&l, log)).0, Err(want));
        assert!(!temp.exists());
    }

    /// `l` with the caches of `cache_roots` for a `HOME` and a `tmp` in `dir`, the home cache
    /// made (0700): the lookup, the home cache and the temporary folder.
    fn home_and_tmp(dir: &TempDir, l: Lookup) -> (Lookup, PathBuf, PathBuf) {
        let (home, tmp) = (dir.0.join("home"), dir.0.join("tmp"));
        fs::create_dir(&tmp).unwrap();
        let mut b = fs::DirBuilder::new();
        b.recursive(true).mode(0o700);
        b.create(home.join(".cache/unkernel")).unwrap();
        let home = home.display().to_string();
        let (cache, temp) = cache_roots(env_of(&[("HOME", &home)]), &dir.0, &tmp);
        let (c, t) = (cache.clone().unwrap(), temp.clone().unwrap());
        assert_eq!(t, temp_in(&tmp));
        (Lookup { cache, temp, ..l }, c, t)
    }

    #[test]
    fn a_safe_home_cache_that_cannot_be_written_sends_the_download_to_the_temp_folder() {
        let (dir, s) = (TempDir::new(), mirror(|_| {}, &[]));
        let (l, cache, temp) = home_and_tmp(&dir, lk(&dir, at(&s)));
        let Some(_closed) = NoWrites::new(&cache) else {
            return;
        };
        let get = || with_release(&l, |r, log| release_distro(&l, r, "alpine", log));
        let (r, lines) = get();
        let file = temp.join(url_tag(&s.origin())).join("alpine.erofs");
        assert_eq!(r, Ok(file.clone()));
        assert_eq!(fs::read(&file).unwrap(), image());
        assert_eq!(lines.len(), 2, "{lines:?}");
        assert!(lines[1].starts_with("[host] downloaded "), "{lines:?}");
        let rec = fs::symlink_metadata(suffixed(&file, ".verified")).unwrap();
        assert!(rec.is_file() && rec.mode() & 0o777 == 0o600, "{rec:?}");
        let md = fs::symlink_metadata(&temp).unwrap();
        assert!(md.is_dir() && md.mode() & 0o777 == 0o700, "{md:?}");
        assert!(names(&cache).is_empty());
        // The next run finds it there.
        let (r, lines) = get();
        assert_eq!(r, Ok(file));
        assert_eq!(lines.len(), 1, "{lines:?}");
        assert_eq!(
            paths(&s),
            ["/distros.json", "/alpine.erofs", "/distros.json"]
        );
        // A versioned release: the newest's tag is kept there too, and read from there.
        let under = |n: &str| format!("download/{TAG}/{n}");
        let mut files: Vec<_> = release_files()
            .into_iter()
            .map(|(n, b)| (under(&n), b))
            .collect();
        files.push(release_files().swap_remove(0));
        let s = Server::files(files, &[]);
        let l = Lookup {
            release_url: None,
            latest: format!("{}/page.json", s.origin()),
            downloads: format!("{}/download/", s.origin()),
            ..l
        };
        let get = || with_release(&l, |r, log| release_distro(&l, r, "alpine", log)).0;
        let file = temp.join(TAG).join("alpine.erofs");
        assert_eq!(get(), Ok(file.clone()));
        assert_eq!(
            fs::read_to_string(temp.join("latest")).unwrap(),
            format!("{TAG}\n")
        );
        assert_eq!(get(), Ok(file));
        let asked = [
            "page.json".into(),
            under("distros.json"),
            under("alpine.erofs"),
        ];
        assert_eq!(paths(&s), asked.map(|p| format!("/{p}")));
        assert!(names(&cache).is_empty());
    }

    #[test]
    fn a_read_only_home_cache_that_holds_the_file_is_used() {
        let (dir, s) = (TempDir::new(), mirror(|_| {}, &[]));
        let (l, cache, temp) = home_and_tmp(&dir, lk(&dir, at(&s)));
        let get = || with_release(&l, |r, log| release_distro(&l, r, "alpine", log));
        let f = get().0.unwrap();
        assert_eq!(f, cache.join(url_tag(&s.origin())).join("alpine.erofs"));
        // Now no file can be made there, as in a cache of root's.
        let Some(_root) = NoWrites::new(&cache) else {
            return;
        };
        let Some(_tag) = NoWrites::new(f.parent().unwrap()) else {
            return;
        };
        let (r, lines) = get();
        assert_eq!(r, Ok(f));
        assert_eq!(lines.len(), 1, "{lines:?}");
        assert_eq!(paths(&s)[2..], ["/distros.json"]);
        assert!(!temp.exists());
    }

    #[test]
    fn a_read_only_cache_that_holds_the_newest_release_is_used_without_keeping_latest() {
        let under = |n: &str| format!("download/{TAG}/{n}");
        let mut files: Vec<_> = release_files()
            .into_iter()
            .map(|(n, b)| (under(&n), b))
            .collect();
        files.push(release_files().swap_remove(0));
        let s = Server::files(files, &[]);
        // No temporary folder (as with UNKERNEL_CACHE_DIR), or one the group can write.
        for spare in [false, true] {
            let dir = TempDir::new();
            let l = Lookup {
                latest: format!("{}/page.json", s.origin()),
                downloads: format!("{}/download/", s.origin()),
                ..lk(&dir, None)
            };
            let (l, cache, tried) = if spare {
                let (l, cache, temp) = home_and_tmp(&dir, l);
                fs::DirBuilder::new().mode(0o700).create(&temp).unwrap();
                fs::set_permissions(&temp, fs::Permissions::from_mode(0o770)).unwrap();
                let tried = format!("{} and {}", cache.display(), temp.display());
                (l, cache, tried)
            } else {
                (l, dir.cache(), dir.cache().display().to_string())
            };
            // TAG's files, as a build pinned to TAG leaves them: no `latest`.
            let tag = cache.join(TAG);
            fs::DirBuilder::new().mode(0o700).create(&tag).unwrap();
            for (n, b) in release_files() {
                fs::write(tag.join(n), b).unwrap();
            }
            let Some(_root) = NoWrites::new(&cache) else {
                return;
            };
            let Some(_tag) = NoWrites::new(&tag) else {
                return;
            };
            let asked = s.log().len();
            let (r, lines) = with_release(&l, |r, log| {
                Ok((
                    release_distro(&l, r, "alpine", log)?,
                    release_kernel(&l, r, log)?,
                ))
            });
            let want = (tag.join("alpine.erofs"), tag.join("unkernel-up.wasm"));
            assert_eq!(r, Ok(want), "spare {spare}");
            let not_kept = format!(
                "[host] cannot write page.json and latest: no folder for the downloads (tried {tried}): missing and cannot be made, cannot be written, a symlink, not ours, or writable by others; set UNKERNEL_CACHE_DIR"
            );
            let base = format!("{}/download/{TAG}/", s.origin());
            assert_eq!(lines, [not_kept, format!("[host] release {TAG} ({base})")]);
            // Only the tag was asked for.
            assert_eq!(paths(&s)[asked..], ["/page.json"], "spare {spare}");
            assert_eq!(names(&cache), [TAG]);
            let all = [
                "alpine.erofs",
                "distros.json",
                "page.json",
                "unkernel-up.wasm",
            ];
            assert_eq!(names(&tag), all);
            assert_eq!(fs::read(tag.join("alpine.erofs")).unwrap(), image());
            if let Some(t) = &l.temp {
                assert!(names(t).is_empty());
            }
        }
    }

    #[test]
    fn the_offline_message_names_the_latest_that_would_be_kept() {
        let dir = TempDir::new();
        let err = |l: &Lookup| logged(|log| release(l, log)).0.unwrap_err();
        let tail = |kept: String| {
            format!(
                "; unkernel looks up its newest release there once and keeps the tag in {kept}; connect to the network and try again, or set UNKERNEL_RELEASE_URL"
            )
        };
        let e = err(&lk(&dir, None));
        assert!(
            e.starts_with("cannot read http://127.0.0.1:1/page.json: "),
            "{e}"
        );
        let kept = dir.cache().join("latest").display().to_string();
        assert!(e.ends_with(&tail(kept)), "{e}");
        // With a temporary folder after the home cache, the release's folder decides, as for
        // the release's files.
        let (l, cache, temp) = home_and_tmp(&dir, lk(&dir, None));
        let kept = format!(
            "{}, or in {} when it cannot write the release's folder in {}",
            cache.join("latest").display(),
            temp.join("latest").display(),
            cache.display()
        );
        let e = err(&l);
        assert!(e.ends_with(&tail(kept)), "{e}");
        assert!(!temp.exists());
    }

    #[test]
    fn when_neither_folder_can_be_written_the_error_names_both() {
        let (dir, s) = (TempDir::new(), mirror(|_| {}, &[]));
        let (l, cache, temp) = home_and_tmp(&dir, lk(&dir, at(&s)));
        let Some(_closed) = NoWrites::new(&cache) else {
            return;
        };
        let want = format!(
            "no folder for the downloads (tried {} and {}): missing and cannot be made, cannot be written, a symlink, not ours, or writable by others; set UNKERNEL_CACHE_DIR",
            cache.display(),
            temp.display()
        );
        // Group-writable, or a symlink to a folder of ours, each holding the release; a regular
        // file. Nothing is read from them or written to them.
        let (tag, target) = (url_tag(&s.origin()), dir.0.join("target"));
        let holding = |d: &Path| {
            let mut b = fs::DirBuilder::new();
            b.recursive(true).mode(0o700).create(d.join(&tag)).unwrap();
            for (n, bytes) in &release_files()[1..3] {
                fs::write(d.join(&tag).join(n), bytes).unwrap();
            }
            d.to_path_buf()
        };
        let cases: [(&str, &dyn Fn() -> Option<PathBuf>); 3] = [
            ("group-writable", &|| {
                let d = holding(&temp);
                fs::set_permissions(&temp, fs::Permissions::from_mode(0o770)).unwrap();
                Some(d)
            }),
            ("a symlink", &|| {
                let d = holding(&target);
                std::os::unix::fs::symlink(&target, &temp).unwrap();
                Some(d)
            }),
            ("a regular file", &|| {
                fs::write(&temp, "theirs").unwrap();
                None
            }),
        ];
        for (what, make) in cases {
            let asked = s.log().len();
            let held = make();
            let (r, lines) = with_release(&l, |r, log| release_distro(&l, r, "alpine", log));
            assert_eq!(r, Err(want.clone()), "{what}");
            assert_eq!(lines.len(), 1, "{what}: {lines:?}");
            assert_eq!(paths(&s)[asked..], ["/distros.json"], "{what}");
            match held {
                Some(d) => {
                    let left = names(&d.join(&tag));
                    assert_eq!(left, ["alpine.erofs", "distros.json"], "{what}");
                    fs::remove_dir_all(&d).unwrap();
                    let _ = fs::remove_file(&temp);
                }
                None => {
                    assert_eq!(fs::read_to_string(&temp).unwrap(), "theirs");
                    fs::remove_file(&temp).unwrap();
                }
            }
            assert!(names(&cache).is_empty(), "{what}");
        }
    }

    #[test]
    fn a_release_url_downloads_and_checks() {
        let (dir, s) = (TempDir::new(), mirror(|_| {}, &[]));
        let l = lk(&dir, at(&s));
        let tag = url_tag(&s.origin());
        let (r, lines) = with_release(&l, |r, log| {
            assert_eq!(
                r,
                &Release {
                    tag: tag.clone(),
                    base: format!("{}/", s.origin()),
                    dir: dir.cache().join(&tag),
                    spare: None,
                    latest: None,
                }
            );
            release_distro(&l, r, "alpine", log)
        });
        let want = dir.cache().join(&tag).join("alpine.erofs");
        assert_eq!(r, Ok(want.clone()));
        assert_eq!(fs::read(&want).unwrap(), image());
        let url = format!("{}/alpine.erofs", s.origin());
        let downloaded = format!(
            "[host] downloaded {url} ({} bytes) to {}",
            image().len(),
            want.display()
        );
        assert_eq!(
            lines,
            [
                format!("[host] release {tag} ({}/)", s.origin()),
                downloaded
            ]
        );
        assert_eq!(paths(&s), ["/distros.json", "/alpine.erofs"]);
        // The index and the record of the check are kept beside the image, as Node keeps them.
        assert_eq!(
            names(&dir.cache().join(&tag)),
            ["alpine.erofs", "alpine.erofs.verified", "distros.json"]
        );
        let index = fs::read(dir.cache().join(&tag).join("distros.json")).unwrap();
        assert_eq!(index, release_files()[1].1);
    }

    #[test]
    fn the_cache_is_used_offline() {
        let (dir, s) = (TempDir::new(), mirror(|_| {}, &[]));
        let l = lk(&dir, at(&s));
        let get = || {
            with_release(&l, |r, log| {
                Ok((
                    release_distro(&l, r, "alpine", log)?,
                    release_kernel(&l, r, log)?,
                ))
            })
        };
        let first = get().0.unwrap();
        assert_eq!(s.log().len(), 4, "{:?}", s.log());
        let (again, lines) = get();
        assert_eq!(again, Ok(first.clone()));
        // A URL release's indexes are read again; the files come from the cache.
        assert_eq!(paths(&s)[4..], ["/distros.json", "/page.json"]);
        assert_eq!(lines.len(), 1, "{lines:?}");
        assert!(lines[0].starts_with("[host] release url-"), "{lines:?}");
        drop(s);
        assert_eq!(get().0, Ok(first));
    }

    #[test]
    fn a_versioned_release_uses_its_cached_index_without_the_network() {
        let under = |n: &str| format!("download/{TAG}/{n}");
        let files = release_files().into_iter().map(|(n, b)| (under(&n), b));
        let s = Server::files(files.collect(), &[]);
        let dir = TempDir::new();
        let l = Lookup {
            build_tag: Some(TAG.into()),
            downloads: format!("{}/download/", s.origin()),
            ..lk(&dir, None)
        };
        let get = || with_release(&l, |r, log| release_distro(&l, r, "alpine", log)).0;
        let f = get().unwrap();
        let asked = ["distros.json", "alpine.erofs"].map(|n| format!("/{}", under(n)));
        assert_eq!(paths(&s), asked);
        assert_eq!(get(), Ok(f.clone()));
        assert_eq!(s.log().len(), 2, "{:?}", s.log());
        drop(s);
        assert_eq!(get(), Ok(f.clone()));
        assert_eq!(fs::read(&f).unwrap(), image());
    }

    #[test]
    fn a_url_release_reads_its_index_on_every_run() {
        let (dir, s) = (TempDir::new(), mirror(|_| {}, &[]));
        let l = lk(&dir, at(&s));
        let get = || with_release(&l, |r, log| release_distro(&l, r, "alpine", log)).0;
        let f = get().unwrap();
        assert_eq!(get(), Ok(f.clone()));
        assert_eq!(paths(&s)[2..], ["/distros.json"]);
        // The image is rebuilt in place at the release, with the same size.
        let image2: Vec<u8> = image().iter().map(|b| !b).collect();
        let mut files = release_folder(TAG, &kernel(), &image2);
        for name in ["distros.json", "alpine.erofs"] {
            s.set_file(name, served(&mut files, name).clone());
        }
        assert_eq!(get(), Ok(f.clone()));
        assert_eq!(paths(&s)[3..], ["/distros.json", "/alpine.erofs"]);
        assert_eq!(fs::read(&f).unwrap(), image2);
        // Offline, the index kept by the last run names the new image.
        drop(s);
        assert_eq!(get(), Ok(f.clone()));
        assert_eq!(fs::read(&f).unwrap(), image2);
    }

    /// The mtime of `f` in ns, as Node's `mtimeNs`.
    fn ns_of(f: &Path) -> String {
        let t = fs::metadata(f).unwrap().modified().unwrap();
        t.duration_since(UNIX_EPOCH).unwrap().as_nanos().to_string()
    }

    /// Node's `<file>.verified` for `f` with the bytes `b`, as its `JSON.stringify` writes it.
    fn node_record(f: &Path, b: &[u8]) -> String {
        let (n, ns, h) = (b.len(), ns_of(f), sha(b));
        format!(r#"{{"size":{n},"mtimeNs":"{ns}","sha256":"{h}"}}"#)
    }

    /// Flips byte 1000 of `f` in place, then sets its mtime to `mtime`.
    fn flip_in_place(f: &Path, mtime: SystemTime) {
        let h = fs::OpenOptions::new()
            .read(true)
            .write(true)
            .open(f)
            .unwrap();
        let mut b = [0];
        h.read_exact_at(&mut b, 1000).unwrap();
        h.write_all_at(&[b[0] ^ 1], 1000).unwrap();
        h.set_modified(mtime).unwrap();
    }

    /// Makes `p` a folder with a file in it: a rename over it fails.
    fn block(p: &Path) {
        let mut b = fs::DirBuilder::new();
        b.recursive(true).mode(0o700).create(p).unwrap();
        fs::write(p.join("x"), "").unwrap();
    }

    #[test]
    fn a_download_writes_nodes_verified_record() {
        let (dir, s) = (TempDir::new(), mirror(|_| {}, &[]));
        let l = lk(&dir, at(&s));
        let (r, _) = with_release(&l, |r, log| {
            let distro = release_distro(&l, r, "alpine", log)?;
            Ok([(distro, image()), (release_kernel(&l, r, log)?, kernel())])
        });
        for (f, b) in r.unwrap() {
            let rec = suffixed(&f, ".verified");
            let md = fs::symlink_metadata(&rec).unwrap();
            assert!(md.is_file() && md.mode() & 0o777 == 0o600, "{rec:?}");
            assert_eq!(fs::read_to_string(&rec).unwrap(), node_record(&f, &b));
        }
    }

    #[test]
    fn a_record_that_matches_saves_the_hash() {
        let (dir, s) = (TempDir::new(), mirror(|_| {}, &[]));
        let l = lk(&dir, at(&s));
        let get = || with_release(&l, |r, log| release_distro(&l, r, "alpine", log)).0;
        let f = get().unwrap();
        // Node's record, as it writes it under umask 022.
        let rec = suffixed(&f, ".verified");
        fs::remove_file(&rec).unwrap();
        fs::write(&rec, node_record(&f, &image())).unwrap();
        fs::set_permissions(&rec, fs::Permissions::from_mode(0o644)).unwrap();
        // A change that keeps the size and the mtime is not seen: no hash is made.
        flip_in_place(&f, fs::metadata(&f).unwrap().modified().unwrap());
        assert_eq!(get(), Ok(f.clone()));
        assert_eq!(paths(&s)[2..], ["/distros.json"]);
        let mut flipped = image();
        flipped[1000] ^= 1;
        assert!(fs::read(&f).unwrap() == flipped, "the image was hashed");
    }

    #[test]
    fn an_in_place_change_is_hashed_and_downloaded_again() {
        let (dir, s) = (TempDir::new(), mirror(|_| {}, &[]));
        let l = lk(&dir, at(&s));
        let get = || with_release(&l, |r, log| release_distro(&l, r, "alpine", log)).0;
        let f = get().unwrap();
        let later = fs::metadata(&f).unwrap().modified().unwrap() + Duration::from_secs(2);
        flip_in_place(&f, later);
        let changed = ns_of(&f);
        assert_eq!(get(), Ok(f.clone()));
        assert_eq!(paths(&s)[2..], ["/distros.json", "/alpine.erofs"]);
        assert!(
            fs::read(&f).unwrap() == image(),
            "the change is still there"
        );
        let rec = fs::read_to_string(suffixed(&f, ".verified")).unwrap();
        assert_eq!(rec, node_record(&f, &image()));
        assert!(!rec.contains(&changed), "{rec}");
    }

    #[test]
    fn a_record_that_is_broken_foreign_or_not_ours_costs_one_hash() {
        let (dir, s) = (TempDir::new(), mirror(|_| {}, &[]));
        let l = lk(&dir, at(&s));
        let get = || with_release(&l, |r, log| release_distro(&l, r, "alpine", log)).0;
        let f = get().unwrap();
        let rec = suffixed(&f, ".verified");
        let good = fs::read_to_string(&rec).unwrap();
        let foreign = good.replace(&sha(&image()), &"0".repeat(64));
        // A good record in other bytes than a rewrite's: a write through the link would show.
        let v: Value = serde_json::from_str(&good).unwrap();
        let (h, n, ns) = (&v["sha256"], &v["size"], &v["mtimeNs"]);
        let theirs = format!(r#"{{"sha256":{h},"size":{n},"mtimeNs":{ns}}}"#);
        assert_ne!(theirs, good);
        let e = Entry {
            file: "alpine.erofs".into(),
            size: image().len() as u64,
            sha256: sha(&image()),
        };
        fs::write(&rec, &theirs).unwrap();
        assert!(recorded(&f, &fs::metadata(&f).unwrap(), &e), "{theirs}");
        let elsewhere = dir.0.join("elsewhere");
        let cases: [(&str, &dyn Fn()); 4] = [
            ("garbage", &|| fs::write(&rec, "{\"size\":").unwrap()),
            ("another hash", &|| fs::write(&rec, &foreign).unwrap()),
            ("a symlink to a good one", &|| {
                fs::write(&elsewhere, &theirs).unwrap();
                fs::remove_file(&rec).unwrap();
                std::os::unix::fs::symlink(&elsewhere, &rec).unwrap();
            }),
            ("a good one writable by others", &|| {
                fs::write(&rec, &good).unwrap();
                fs::set_permissions(&rec, fs::Permissions::from_mode(0o666)).unwrap();
            }),
        ];
        for (what, make) in cases {
            let asked = s.log().len();
            make();
            assert_eq!(get(), Ok(f.clone()), "{what}");
            assert_eq!(paths(&s)[asked..], ["/distros.json"], "{what}");
            // Hashed, and recorded afresh.
            let md = fs::symlink_metadata(&rec).unwrap();
            assert!(md.is_file() && md.mode() & 0o777 == 0o600, "{what}");
            assert_eq!(fs::read_to_string(&rec).unwrap(), good, "{what}");
        }
        // The link was replaced, not written through.
        assert_eq!(fs::read_to_string(&elsewhere).unwrap(), theirs);
    }

    #[test]
    fn a_record_that_cannot_be_written_does_not_fail_the_run() {
        let (dir, s) = (TempDir::new(), mirror(|_| {}, &[]));
        let l = lk(&dir, at(&s));
        let tag = dir.cache().join(url_tag(&s.origin()));
        let rec = tag.join("alpine.erofs.verified");
        block(&rec);
        let get = || with_release(&l, |r, log| release_distro(&l, r, "alpine", log));
        let (r, lines) = get();
        assert_eq!(r, Ok(tag.join("alpine.erofs")));
        assert_eq!(lines.len(), 2, "{lines:?}");
        assert!(lines[0].starts_with("[host] release "), "{lines:?}");
        assert!(lines[1].starts_with("[host] downloaded "), "{lines:?}");
        // The next run hashes the image again.
        let (r, lines) = get();
        assert_eq!(r, Ok(tag.join("alpine.erofs")));
        assert_eq!(lines.len(), 1, "{lines:?}");
        assert_eq!(
            paths(&s),
            ["/distros.json", "/alpine.erofs", "/distros.json"]
        );
        assert_eq!(fs::read(tag.join("alpine.erofs")).unwrap(), image());
        let left = ["alpine.erofs", "alpine.erofs.verified", "distros.json"];
        assert_eq!(names(&tag), left);
        assert_eq!(names(&rec), ["x"]);
    }

    #[test]
    fn the_latest_tag_is_read_once() {
        let (dir, s) = (TempDir::new(), mirror(|_| {}, &[]));
        let l = Lookup {
            latest: format!("{}/page.json", s.origin()),
            ..lk(&dir, None)
        };
        let (r, lines) = logged(|log| release(&l, log));
        let base = format!("http://127.0.0.1:1/download/{TAG}/");
        let want = Release {
            tag: TAG.into(),
            base: base.clone(),
            dir: dir.cache().join(TAG),
            spare: None,
            latest: None,
        };
        assert_eq!(r, Ok(want));
        assert_eq!(lines, [format!("[host] release {TAG} ({base})")]);
        let latest = fs::read_to_string(dir.cache().join("latest")).unwrap();
        assert_eq!(latest, "v9.9.9-test\n");
        let page = fs::read(dir.cache().join(TAG).join("page.json")).unwrap();
        assert_eq!(page, release_files()[0].1);
        assert_eq!(paths(&s), ["/page.json"]);
        let (r, _) = logged(|log| release(&l, log));
        assert_eq!(r.unwrap().tag, TAG);
        assert_eq!(paths(&s), ["/page.json"], "page.json was read again");
        // The build's tag comes first, and needs no request.
        let built = Lookup {
            build_tag: Some("v1.2.3".into()),
            ..l.clone()
        };
        let (r, _) = logged(|log| release(&built, log));
        assert_eq!(r.unwrap().base, "http://127.0.0.1:1/download/v1.2.3/");
        assert_eq!(s.log().len(), 1);
    }

    #[test]
    fn a_size_or_hash_mismatch_is_refused() {
        let flip = |f: &mut Vec<u8>| f[1000] ^= 1;
        let longer = |f: &mut Vec<u8>| f.push(0);
        let shorter = |f: &mut Vec<u8>| {
            f.pop();
        };
        let n = image().len();
        for (change, got) in [
            (
                &flip as &dyn Fn(&mut Vec<u8>),
                format!("got {n} bytes with SHA-256 "),
            ),
            (&longer, format!("got more than {n} bytes, ")),
            (&shorter, format!("got {} bytes with SHA-256 ", n - 1)),
        ] {
            let s = mirror(|f| change(served(f, "alpine.erofs")), &[]);
            let dir = TempDir::new();
            let l = lk(&dir, at(&s));
            let (r, _) = with_release(&l, |r, log| release_distro(&l, r, "alpine", log));
            let e = r.unwrap_err();
            let url = format!("{}/alpine.erofs", s.origin());
            assert!(e.starts_with(&format!("{url}: {got}")), "{e}");
            let says = format!("distros.json says {n} bytes, {}", sha(&image()));
            assert!(e.ends_with(&says), "{e}");
            let tag = dir.cache().join(url_tag(&s.origin()));
            assert_eq!(names(&tag), ["distros.json"]);
        }
    }

    #[test]
    fn a_broken_download_leaves_no_image() {
        // Request 0 is distros.json, 1 the image.
        for (reply, want) in [(Reply::Short, "download of "), (Reply::Status(500), "GET ")] {
            let (dir, s) = (TempDir::new(), mirror(|_| {}, &[(1, reply)]));
            let l = lk(&dir, at(&s));
            let (r, _) = with_release(&l, |r, log| release_distro(&l, r, "alpine", log));
            let e = r.unwrap_err();
            let url = format!("{}/alpine.erofs", s.origin());
            assert!(e.starts_with(&format!("{want}{url}")), "{reply:?}: {e}");
            let tag = dir.cache().join(url_tag(&s.origin()));
            assert_eq!(names(&tag), ["distros.json"], "{reply:?}");
        }
        // The rename fails: the image's name is a folder with a file in it.
        let (dir, s) = (TempDir::new(), mirror(|_| {}, &[]));
        let tag = dir.cache().join(url_tag(&s.origin()));
        fs::create_dir_all(tag.join("alpine.erofs")).unwrap();
        fs::write(tag.join("alpine.erofs/x"), "").unwrap();
        let l = lk(&dir, at(&s));
        let (r, _) = with_release(&l, |r, log| release_distro(&l, r, "alpine", log));
        let e = r.unwrap_err();
        assert!(
            e.contains(&tag.join("alpine.erofs").display().to_string()),
            "{e}"
        );
        assert_eq!(names(&tag), ["alpine.erofs", "distros.json"]);
        assert_eq!(names(&tag.join("alpine.erofs")), ["x"]);
    }

    /// The inode and size of each `alpine.erofs.part-*` in `dir`.
    fn parts(dir: &Path) -> Vec<(u64, u64)> {
        let Ok(list) = fs::read_dir(dir) else {
            return Vec::new();
        };
        let part = |e: &fs::DirEntry| {
            e.file_name()
                .to_string_lossy()
                .starts_with("alpine.erofs.part-")
        };
        let list = list
            .flatten()
            .filter(part)
            .filter_map(|e| e.metadata().ok());
        list.map(|m| (m.ino(), m.len())).collect()
    }

    /// Waits until `f` holds; fails after 10 s.
    fn until(what: &str, f: impl Fn() -> bool) {
        let start = std::time::Instant::now();
        while !f() {
            assert!(
                start.elapsed() < std::time::Duration::from_secs(10),
                "{what}"
            );
            std::thread::sleep(std::time::Duration::from_millis(1));
        }
    }

    #[test]
    fn two_downloads_of_one_file_never_publish_a_part() {
        // One process, so one pid. Requests: A's index and image (held after 64 KiB), then B's
        // index and image (stalled after 64 KiB until the server goes).
        const FIRST: u64 = 64 << 10;
        let replies = [(1, Reply::HoldAfter(FIRST)), (3, Reply::StallAfter(FIRST))];
        let (dir, s) = (TempDir::new(), mirror(|_| {}, &replies));
        let l = lk(&dir, at(&s));
        let tag = dir.cache().join(url_tag(&s.origin()));
        // A host reads the image as soon as it has the path.
        let host = |l: Lookup| {
            std::thread::spawn(move || {
                let read = |f: PathBuf| fs::read(f).map_err(|e| e.to_string());
                with_release(&l, |r, log| {
                    release_distro(&l, r, "alpine", log).and_then(read)
                })
                .0
            })
        };
        let a = host(l.clone());
        until("A's part has its first bytes", || {
            parts(&tag).iter().any(|&(_, n)| n == FIRST)
        });
        let first = parts(&tag)[0].0;
        let b = host(l.clone());
        until("B's part has its first bytes", || {
            parts(&tag)
                .iter()
                .any(|&(ino, n)| ino != first && n == FIRST)
        });
        s.release();
        assert!(a.join().unwrap() == Ok(image()), "A read another image");
        let url = format!("{}/alpine.erofs", s.origin());
        drop(s);
        // B's body ends where the server went: a clean error.
        let e = b.join().unwrap().unwrap_err();
        assert!(
            e.starts_with(&format!("download of {url} broke off ")),
            "{e}"
        );
        assert_eq!(fs::read(tag.join("alpine.erofs")).unwrap(), image());
        let left = ["alpine.erofs", "alpine.erofs.verified", "distros.json"];
        assert_eq!(names(&tag), left);
    }

    #[test]
    fn a_leftover_part_is_removed_only_when_nobody_holds_or_writes_it() {
        let (dir, s) = (TempDir::new(), mirror(|_| {}, &[]));
        let l = lk(&dir, at(&s));
        let (dead, dead2) = (dead_pid(), dead_pid());
        let alive = std::os::unix::process::parent_id();
        let (r, _) = with_release(&l, |r, log| {
            let part = |s: &str| r.dir.join(format!("alpine.erofs.part-{s}"));
            // Nobody holds these: Node's name of a pid that is gone, and ours whatever its pid.
            let stale = [
                part(&dead.to_string()),
                part(&format!("{alive}-0123456789abcdef")),
            ];
            // A download that is still running holds its part; another image's part and a
            // name that is no part's are left alone too.
            let held = part(&dead2.to_string());
            let others = [
                held.clone(),
                // Node's name of a live download: it holds no lock, but its pid is there.
                part(&alive.to_string()),
                r.dir.join(format!("debian.erofs.part-{dead}")),
                part("x1"),
            ];
            for p in stale.iter().chain(&others) {
                fs::write(p, "old").unwrap();
            }
            let lock = locked(&held);
            release_distro(&l, r, "alpine", log)?;
            assert!(stale.iter().all(|p| !p.exists()), "{:?}", names(&r.dir));
            assert!(others.iter().all(|p| p.exists()), "{:?}", names(&r.dir));
            // A run that takes the file from the cache removes them too, after the index alone.
            let asked = s.log().len();
            for p in &stale {
                fs::write(p, "old").unwrap();
            }
            release_distro(&l, r, "alpine", log)?;
            assert_eq!(paths(&s)[asked..], ["/distros.json"]);
            assert!(stale.iter().all(|p| !p.exists()), "{:?}", names(&r.dir));
            assert!(others.iter().all(|p| p.exists()), "{:?}", names(&r.dir));
            drop(lock);
            Ok(())
        });
        assert_eq!(r, Ok(()));
    }

    #[test]
    fn an_unchanged_index_is_not_written_again() {
        let (dir, s) = (TempDir::new(), mirror(|_| {}, &[]));
        let l = lk(&dir, at(&s));
        let get = || with_release(&l, |r, log| release_distro(&l, r, "alpine", log));
        let f = get().0.unwrap();
        // The release folder cannot be written any more, as in a cache of root's.
        let tag = f.parent().unwrap().to_path_buf();
        let Some(_closed) = NoWrites::new(&tag) else {
            return;
        };
        let (r, lines) = get();
        assert_eq!(r, Ok(f.clone()));
        assert_eq!(lines.len(), 1, "{lines:?}");
        // A changed index is written, and that it cannot be is one line.
        let mut index: Value = serde_json::from_slice(&release_files()[1].1).unwrap();
        index["abi"] = 5.into();
        s.set_file("distros.json", index.to_string().into_bytes());
        let (r, lines) = get();
        assert_eq!(r, Ok(f));
        let failed = format!(
            "[host] cannot write {}: ",
            tag.join("distros.json").display()
        );
        assert_eq!(lines.len(), 2, "{lines:?}");
        assert!(lines[1].starts_with(&failed), "{lines:?}");
        assert_eq!(paths(&s)[2..], ["/distros.json", "/distros.json"]);
    }

    #[test]
    fn an_index_that_cannot_be_written_does_not_fail_the_run() {
        // The index's name is a folder with a file in it: the rename fails.
        let (dir, s) = (TempDir::new(), mirror(|_| {}, &[]));
        let l = lk(&dir, at(&s));
        let tag = dir.cache().join(url_tag(&s.origin()));
        block(&tag.join("distros.json"));
        let (r, lines) = with_release(&l, |r, log| release_distro(&l, r, "alpine", log));
        assert_eq!(r, Ok(tag.join("alpine.erofs")));
        assert_eq!(fs::read(tag.join("alpine.erofs")).unwrap(), image());
        let failed = format!(
            "[host] cannot write {}: ",
            tag.join("distros.json").display()
        );
        assert_eq!(lines.len(), 3, "{lines:?}");
        assert!(lines[1].starts_with(&failed), "{lines:?}");
        // The newest release's page.json.
        let s = mirror(|_| {}, &[]);
        let dir = TempDir::new();
        let l = Lookup {
            latest: format!("{}/page.json", s.origin()),
            ..lk(&dir, None)
        };
        block(&dir.cache().join(TAG).join("page.json"));
        let (r, lines) = logged(|log| release(&l, log));
        assert_eq!(r.map(|r| r.tag), Ok(TAG.to_string()));
        let failed = format!(
            "[host] cannot write {}: ",
            dir.cache().join(TAG).join("page.json").display()
        );
        assert_eq!(lines.len(), 2, "{lines:?}");
        assert!(lines[0].starts_with(&failed), "{lines:?}");
        assert_eq!(
            fs::read_to_string(dir.cache().join("latest")).unwrap(),
            "v9.9.9-test\n"
        );
    }

    #[test]
    fn a_latest_that_is_junk_or_not_ours_is_refused() {
        let s = mirror(|_| {}, &[]);
        let dir = TempDir::new();
        let l = Lookup {
            latest: format!("{}/page.json", s.origin()),
            ..lk(&dir, None)
        };
        let latest = dir.cache().join("latest");
        let other = dir.0.join("tag");
        fs::write(&other, "v1.2.3\n").unwrap();
        let tag = |mode| {
            fs::write(&latest, "v1.2.3\n").unwrap();
            fs::set_permissions(&latest, fs::Permissions::from_mode(mode)).unwrap();
        };
        let cases: [(&str, &dyn Fn()); 5] = [
            ("junk", &|| fs::write(&latest, "not a tag\n").unwrap()),
            ("a path", &|| fs::write(&latest, "../x").unwrap()),
            ("writable by the group", &|| tag(0o664)),
            ("writable by others", &|| tag(0o646)),
            ("a symlink", &|| {
                std::os::unix::fs::symlink(&other, &latest).unwrap()
            }),
        ];
        let want = format!(
            "{} holds no release tag, or is not a file of ours: remove it to look up the newest release again",
            latest.display()
        );
        for (what, make) in cases {
            let _ = fs::remove_file(&latest);
            make();
            let (r, lines) = logged(|log| release(&l, log));
            assert_eq!(r, Err(want.clone()), "{what}");
            assert!(lines.is_empty(), "{what}: {lines:?}");
        }
        assert_eq!(s.log(), []);
        fs::remove_file(&latest).unwrap();
        tag(0o600);
        assert_eq!(logged(|log| release(&l, log)).0.unwrap().tag, "v1.2.3");
    }

    #[test]
    fn a_cached_file_that_is_a_symlink_or_writable_by_others_is_not_used() {
        for (name, link) in [
            ("alpine.erofs", true),
            ("alpine.erofs", false),
            ("distros.json", true),
            ("distros.json", false),
        ] {
            let (dir, s) = (TempDir::new(), mirror(|_| {}, &[]));
            let l = lk(&dir, at(&s));
            let get = || with_release(&l, |r, log| release_distro(&l, r, "alpine", log)).0;
            let image = get().unwrap();
            let f = image.parent().unwrap().join(name);
            let bytes = fs::read(&f).unwrap();
            let elsewhere = dir.0.join("elsewhere");
            if link {
                fs::rename(&f, &elsewhere).unwrap();
                std::os::unix::fs::symlink(&elsewhere, &f).unwrap();
            } else {
                fs::set_permissions(&f, fs::Permissions::from_mode(0o666)).unwrap();
            }
            let before = s.log().len();
            assert_eq!(get(), Ok(image.clone()), "{name} {link}");
            // Read again from the release, and now a regular file of ours.
            let asked = paths(&s)[before..].to_vec();
            assert!(
                asked.contains(&format!("/{name}")),
                "{name} {link}: {asked:?}"
            );
            let md = fs::symlink_metadata(&f).unwrap();
            assert!(md.is_file() && md.mode() & 0o777 == 0o600, "{name} {link}");
            assert_eq!(fs::read(&f).unwrap(), bytes, "{name} {link}");
            if link {
                assert_eq!(
                    fs::read(&elsewhere).unwrap(),
                    bytes,
                    "the link's target changed"
                );
            }
        }
    }

    #[test]
    fn a_cached_file_that_fails_the_check_is_removed_before_the_download() {
        // Request 0 is distros.json, 1 the image. The bad file has the listed size and no record
        // of a check, so the run hashes it.
        const FIRST: u64 = 64 << 10;
        let bad = |r: &Release| {
            let f = r.dir.join("alpine.erofs");
            let mut b = image();
            b[1000] ^= 1;
            fs::write(&f, b).unwrap();
            f
        };
        let (dir, s) = (
            TempDir::new(),
            mirror(|_| {}, &[(1, Reply::HoldAfter(FIRST))]),
        );
        let l = lk(&dir, at(&s));
        let tag = dir.cache().join(url_tag(&s.origin()));
        let (r, _) = with_release(&l, |r, _| Ok(bad(r)));
        let f = r.unwrap();
        let run = {
            let l = l.clone();
            std::thread::spawn(move || {
                with_release(&l, |r, log| release_distro(&l, r, "alpine", log)).0
            })
        };
        until("the part has its first bytes", || {
            parts(&tag).iter().any(|&(_, n)| n == FIRST)
        });
        // The index is kept by now: a run would take a file there from the cache.
        assert!(tag.join("distros.json").exists());
        assert!(
            !f.exists(),
            "the file that failed the check is there during the download"
        );
        s.release();
        assert_eq!(run.join().unwrap(), Ok(f.clone()));
        assert_eq!(fs::read(&f).unwrap(), image());
        // A download that fails leaves none.
        let (dir, s) = (TempDir::new(), mirror(|_| {}, &[(1, Reply::Status(500))]));
        let l = lk(&dir, at(&s));
        let (r, _) = with_release(&l, |r, log| {
            let f = bad(r);
            assert!(release_distro(&l, r, "alpine", log).is_err());
            Ok(f)
        });
        assert!(!r.unwrap().exists());
        // A checked one that another host puts there during the download stays when it fails.
        let replies = [(1, Reply::HoldAfter(FIRST)), (1, Reply::Short)];
        let (dir, s) = (TempDir::new(), mirror(|_| {}, &replies));
        let l = lk(&dir, at(&s));
        let tag = dir.cache().join(url_tag(&s.origin()));
        let f = with_release(&l, |r, _| Ok(bad(r))).0.unwrap();
        let run = {
            let l = l.clone();
            std::thread::spawn(move || {
                with_release(&l, |r, log| release_distro(&l, r, "alpine", log)).0
            })
        };
        until("the part has its first bytes", || {
            parts(&tag).iter().any(|&(_, n)| n == FIRST)
        });
        let theirs = dir.0.join("theirs");
        fs::write(&theirs, image()).unwrap();
        fs::rename(&theirs, &f).unwrap();
        s.release();
        assert!(run.join().unwrap().is_err());
        assert_eq!(fs::read(&f).unwrap(), image());
    }

    #[test]
    fn a_failed_file_is_removed_only_while_it_is_the_one_checked() {
        let dir = TempDir::new();
        let f = dir.0.join("alpine.erofs");
        fs::write(&f, "bad").unwrap();
        let ino = fs::metadata(&f).unwrap().ino();
        // Another host renames its checked one over the name between the check and the removal.
        let theirs = dir.0.join("theirs");
        fs::write(&theirs, image()).unwrap();
        fs::rename(&theirs, &f).unwrap();
        remove_if_still(&f, ino);
        assert_eq!(fs::read(&f).unwrap(), image());
        remove_if_still(&f, fs::metadata(&f).unwrap().ino());
        assert!(!f.exists());
    }

    #[test]
    fn an_index_over_1_mib_is_the_servers_fault_not_the_networks() {
        let big = vec![b' '; (1 << 20) + 1];
        let s = mirror(|f| *served(f, "distros.json") = big.clone(), &[]);
        let dir = TempDir::new();
        let l = lk(&dir, at(&s));
        let (r, _) = with_release(&l, |r, log| release_distro(&l, r, "alpine", log));
        let url = format!("{}/distros.json", s.origin());
        let want = format!(
            "{url} is over 1 MiB, too large for an index: no distro images for this release at {}/",
            s.origin()
        );
        assert_eq!(r, Err(want));
        // The newest release's page.json.
        let s = mirror(|f| *served(f, "page.json") = big.clone(), &[]);
        let dir = TempDir::new();
        let url = format!("{}/page.json", s.origin());
        let l = Lookup {
            latest: url.clone(),
            ..lk(&dir, None)
        };
        let (r, _) = logged(|log| release(&l, log));
        assert_eq!(
            r,
            Err(format!("{url} is over 1 MiB, too large for an index"))
        );
    }

    #[test]
    fn a_tag_from_latest_that_has_no_release_says_how_to_look_up_again() {
        let s = mirror(|_| {}, &[]);
        let dir = TempDir::new();
        let l = Lookup {
            downloads: format!("{}/download/", s.origin()),
            ..lk(&dir, None)
        };
        let latest = dir.cache().join("latest");
        fs::write(&latest, "v1.2.3\n").unwrap();
        let (r, _) = with_release(&l, |r, log| release_distro(&l, r, "alpine", log));
        let base = format!("{}/download/v1.2.3/", s.origin());
        let want = format!(
            "GET {base}distros.json: 404 Not Found: no distro images for this release at {base}; its tag v1.2.3 is from {}: remove that file to look up the newest release again",
            latest.display()
        );
        assert_eq!(r, Err(want));
        // The build's tag gets no such hint.
        let built = Lookup {
            build_tag: Some("v1.2.3".into()),
            ..l.clone()
        };
        let (r, _) = with_release(&built, |r, log| release_kernel(&built, r, log));
        let want = format!(
            "GET {base}page.json: 404 Not Found: no default kernel for this release at {base}"
        );
        assert_eq!(r, Err(want));
    }

    #[test]
    fn bad_indexes_and_unsafe_folders_are_refused() {
        let index = |entry: Value| json!({ "distros": [entry] }).to_string().into_bytes();
        let good = || {
            let mut e = listed("alpine.erofs", &image());
            e["name"] = "alpine".into();
            e
        };
        let with = |k: &str, v: Value| {
            let mut e = good();
            e[k] = v;
            e
        };
        let bad = [
            with("file", "../x".into()),
            with("file", "alpine.img".into()),
            with("file", "a/b.erofs".into()),
            with("name", "Alpine".into()),
            with("size", (-1).into()),
            with("size", (1_u64 << 53).into()),
            with("size", "1".into()),
            with("sha256", "A".repeat(64).into()),
            with("sha256", "a".repeat(63).into()),
        ];
        for entry in bad {
            let shown = entry.to_string();
            let s = mirror(|f| *served(f, "distros.json") = index(entry), &[]);
            let dir = TempDir::new();
            let l = lk(&dir, at(&s));
            let (r, _) = with_release(&l, |r, log| release_distro(&l, r, "alpine", log));
            let e = r.unwrap_err();
            assert!(e.contains("not a distros.json index"), "{shown}: {e}");
            assert_eq!(paths(&s), ["/distros.json"], "{shown}");
            assert_eq!(names(&dir.cache()), [url_tag(&s.origin())], "{shown}");
        }
        // No distros array; a page.json whose kernel names a path.
        let s = mirror(
            |f| {
                *served(f, "distros.json") = b"{\"distros\": 1}".to_vec();
                let page = json!({ "kernel": listed("../k.wasm", &kernel()) });
                *served(f, "page.json") = page.to_string().into_bytes();
            },
            &[],
        );
        let dir = TempDir::new();
        let l = lk(&dir, at(&s));
        let (r, _) = with_release(&l, |r, log| release_distro(&l, r, "alpine", log));
        assert!(r.unwrap_err().contains("not a distros.json index"));
        let (r, _) = with_release(&l, |r, log| release_kernel(&l, r, log));
        assert!(r.unwrap_err().contains("not a page.json index"));
        // A NAME the index does not have.
        let s = mirror(|_| {}, &[]);
        let l = lk(&dir, at(&s));
        let (r, _) = with_release(&l, |r, log| release_distro(&l, r, "debian", log));
        let e = r.unwrap_err();
        let url = format!("{}/distros.json", s.origin());
        assert_eq!(e, format!("no distro \"debian\" in {url} (it has: alpine)"));
        // A newest release whose tag is not one.
        let s = mirror(
            |f| *served(f, "page.json") = json!({ "tag": "../x" }).to_string().into_bytes(),
            &[],
        );
        let dir = TempDir::new();
        let l = Lookup {
            latest: format!("{}/page.json", s.origin()),
            ..lk(&dir, None)
        };
        let (r, _) = logged(|log| release(&l, log));
        assert!(r.unwrap_err().contains("no release tag"));
        assert!(names(&dir.cache()).is_empty());
        // A cache that others can write, and a tag folder that is a symlink.
        let s = mirror(|_| {}, &[]);
        let dir = TempDir::new();
        let l = lk(&dir, at(&s));
        fs::set_permissions(dir.cache(), fs::Permissions::from_mode(0o777)).unwrap();
        let (r, _) = logged(|log| release(&l, log));
        let e = r.unwrap_err();
        assert!(e.contains(&dir.cache().display().to_string()), "{e}");
        fs::set_permissions(dir.cache(), fs::Permissions::from_mode(0o700)).unwrap();
        let (other, tag) = (TempDir::new(), dir.cache().join(url_tag(&s.origin())));
        std::os::unix::fs::symlink(&other.0, &tag).unwrap();
        let (r, _) = logged(|log| release(&l, log));
        let e = r.unwrap_err();
        assert!(e.contains(&tag.display().to_string()), "{e}");
        assert_eq!(s.log(), []);
        // No cache folder at all.
        let l = Lookup { cache: None, ..l };
        assert!(logged(|log| release(&l, log)).0.is_err());
    }
}
