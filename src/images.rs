// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Distro images: what file system a head holds, and where a distro NAME and the default
//! kernel are found: a source checkout, else the release, downloaded once into Node's cache.

use std::io::{Read, Write};
use std::os::unix::fs::OpenOptionsExt;
use std::path::{Path, PathBuf};

use serde_json::Value;
use sha2::{Digest, Sha256};

use crate::engine;
use crate::http::{self, HttpConfig};
use crate::machine::Distro;

/// Upstream's releases.
pub(crate) const RELEASES: &str = "https://github.com/pithings/unkernel/releases";
/// The default kernel of a source checkout.
pub(crate) const CHECKOUT_KERNEL: &str = "vendor/build/bundle/unkernel.wasm";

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
    /// The newest release's `page.json`.
    pub latest: String,
    pub http: HttpConfig,
}

impl Lookup {
    /// The CLI's lookup: the current directory, the environment, the build's tag.
    pub(crate) fn from_env() -> Lookup {
        let cwd = std::env::current_dir().unwrap_or_default();
        Lookup {
            cache: cache_root(|k| std::env::var(k).ok(), &cwd),
            release_url: std::env::var("UNKERNEL_RELEASE_URL")
                .ok()
                .filter(|u| !u.is_empty()),
            build_tag: option_env!("UNKERNEL_RELEASE_TAG")
                .filter(|t| !t.is_empty())
                .map(String::from),
            latest: format!("{RELEASES}/latest/download/page.json"),
            http: HttpConfig::default(),
            cwd,
        }
    }
}

/// Node's cache folder (js/node/distro-fetch.ts:82-88): `UNKERNEL_CACHE_DIR` (a relative one
/// against `cwd`, as `path.resolve`), else `$XDG_CACHE_HOME/unkernel` (absolute only), else
/// `$HOME/.cache/unkernel`. An empty variable is not set.
pub(crate) fn cache_root(env: impl Fn(&str) -> Option<String>, cwd: &Path) -> Option<PathBuf> {
    let var = |k: &str| env(k).filter(|v| !v.is_empty()).map(PathBuf::from);
    if let Some(d) = var("UNKERNEL_CACHE_DIR") {
        return Some(cwd.join(d));
    }
    let abs = |p: &PathBuf| p.is_absolute();
    if let Some(x) = var("XDG_CACHE_HOME").filter(abs) {
        return Some(x.join("unkernel"));
    }
    var("HOME").filter(abs).map(|h| h.join(".cache/unkernel"))
}

fn hex(b: &[u8]) -> String {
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

/// A release: its tag, the URL of its folder (ending in `/`) and its cache folder.
#[derive(Debug, PartialEq)]
pub(crate) struct Release {
    pub tag: String,
    pub base: String,
    pub dir: PathBuf,
}

/// Makes `dir` (0700) when it is missing; one that others could change is refused.
fn safe_dir(dir: &Path) -> Result<(), String> {
    engine::make_cache_dir(dir);
    if engine::dir_is_safe(dir) {
        return Ok(());
    }
    Err(format!(
        "the download folder {} is missing, a symlink, not ours, or writable by others",
        dir.display()
    ))
}

/// Writes `file` whole through a temporary file and a rename.
fn keep(file: &Path, bytes: &[u8]) -> Result<(), String> {
    engine::store(file, bytes).map_err(|e| format!("cannot write {}: {e}", file.display()))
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
        return Err(Fetch::Status(
            format!("GET {url}: {} {reason}", status.as_u16())
                .trim_end()
                .to_string(),
        ));
    }
    Ok(resp)
}

/// Why a fetch failed: the network (Node's `offline`), or the server's answer.
enum Fetch {
    Net(String),
    Status(String),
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
        .map_err(|e| Fetch::Net(e.to_string()))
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
fn fetch_latest(l: &Lookup, cache: &Path) -> Result<(String, Vec<u8>), String> {
    let url = &l.latest;
    let body = get_small(&http::agent(&l.http), url).map_err(|e| match e {
        Fetch::Status(m) => m,
        Fetch::Net(m) => format!(
            "cannot read {url}: {m}; unkernel looks up its newest release there once and keeps the tag in {}; connect to the network and try again, or set UNKERNEL_RELEASE_URL",
            cache.join("latest").display()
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

/// The release of this run (design 5.5): `release_url`, else the build's tag, else the tag in
/// `<cache>/latest`, else the newest release's, which is kept there. Logs the tag.
pub(crate) fn release(l: &Lookup, log: &dyn Fn(&str)) -> Result<Release, String> {
    let cache = l
        .cache
        .as_deref()
        .ok_or("no folder for the downloads: set UNKERNEL_CACHE_DIR, XDG_CACHE_HOME or HOME")?;
    safe_dir(cache)?;
    let mut page = None;
    let (tag, base) = match (&l.release_url, &l.build_tag) {
        (Some(u), _) => (url_tag(u), one_slash(u)),
        (None, built) => {
            let tag = match built {
                Some(t) => t.clone(),
                None => match read_latest(cache)? {
                    Some(t) => t,
                    None => {
                        let (t, body) = fetch_latest(l, cache)?;
                        page = Some(body);
                        t
                    }
                },
            };
            if !is_tag(&tag) {
                return Err(format!("the build's release tag {tag:?} is not one (v...)"));
            }
            let base = format!("{RELEASES}/download/{tag}/");
            (tag, base)
        }
    };
    let dir = cache.join(&tag);
    safe_dir(&dir)?;
    if let Some(body) = page {
        keep(&dir.join(PAGE), &body)?;
        keep(&cache.join("latest"), format!("{tag}\n").as_bytes())?;
    }
    log(&format!("[host] release {tag} ({base})"));
    Ok(Release { tag, base, dir })
}

const DISTROS: &str = "distros.json";
const PAGE: &str = "page.json";

/// A file that an index lists.
struct Entry {
    file: String,
    size: u64,
    sha256: String,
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

/// `whole`, and its SHA-256 is the entry's.
fn verified(file: &Path, e: &Entry) -> bool {
    whole(file, e.size) && sha256_of(file).is_some_and(|h| h == e.sha256)
}

fn sha256_of(file: &Path) -> Option<String> {
    let mut f = std::fs::File::open(file).ok()?;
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
        r.dir.display()
    )
}

/// The file `name` of the index `index` in the release: from the cache when the cached index
/// lists it and it is there whole; else the index from the release (the cached one when that
/// fails, as Node) and the file, checked, downloaded when it is not there.
fn release_file(
    l: &Lookup,
    r: &Release,
    index: &str,
    name: &str,
    log: &dyn Fn(&str),
) -> Result<PathBuf, String> {
    let kept = r.dir.join(index);
    let cached = engine::file_is_safe(&kept)
        .then(|| std::fs::read(&kept).ok())
        .flatten()
        .and_then(|t| entries(index, &t));
    let find = |list: &[(String, Entry)]| list.iter().position(|(n, _)| n == name);
    if let Some(list) = &cached
        && let Some(i) = find(list)
    {
        let file = r.dir.join(&list[i].1.file);
        if whole(&file, list[i].1.size) {
            return Ok(file);
        }
    }
    let agent = http::agent(&l.http);
    let url = format!("{}{index}", r.base);
    let help = offline_help(index, r);
    let fresh = get_small(&agent, &url).and_then(|text| {
        let list = entries(index, &text)
            .ok_or_else(|| Fetch::Status(format!("{url} is not a {index} index")))?;
        Ok((list, text))
    });
    let list = match (fresh, cached) {
        (Ok((list, text)), _) => {
            keep(&kept, &text)?;
            list
        }
        (Err(_), Some(list)) => list,
        (Err(Fetch::Status(m)), None) => {
            let what = if index == PAGE {
                "default kernel"
            } else {
                "distro images"
            };
            return Err(format!("{m}: no {what} for this release at {}", r.base));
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
    let file = r.dir.join(&e.file);
    if verified(&file, e) {
        return Ok(file);
    }
    // A failed download leaves nothing under the file's name.
    let _ = std::fs::remove_file(&file);
    let url = format!("{}{}", r.base, e.file);
    let got = download(&agent, &url, &file, e, index, &help)?;
    log(&format!(
        "[host] downloaded {url} ({got} bytes) to {}",
        file.display()
    ));
    Ok(file)
}

/// The `FILE.part-<pid>` of a download, removed on every way out.
struct Part(PathBuf);

impl Drop for Part {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.0);
    }
}

/// The process `pid` is gone.
fn gone(pid: libc::pid_t) -> bool {
    // SAFETY: signal 0 sends nothing; kill only checks that the process exists.
    let r = unsafe { libc::kill(pid, 0) };
    r == -1 && std::io::Error::last_os_error().raw_os_error() == Some(libc::ESRCH)
}

/// Removes the `FILE.part-<pid>` files that processes which are gone left behind.
fn remove_stale_parts(file: &Path) {
    let (Some(dir), Some(name)) = (file.parent(), file.file_name().and_then(|n| n.to_str())) else {
        return;
    };
    let prefix = format!("{name}.part-");
    let Ok(list) = std::fs::read_dir(dir) else {
        return;
    };
    for f in list.flatten() {
        let pid = f
            .file_name()
            .to_str()
            .and_then(|n| n.strip_prefix(&prefix))
            .filter(|p| !p.is_empty() && p.bytes().all(|b| b.is_ascii_digit()))
            .and_then(|p| p.parse::<libc::pid_t>().ok())
            .filter(|&p| p > 0);
        if pid.is_some_and(gone) {
            let _ = std::fs::remove_file(f.path());
        }
    }
}

/// Streams `url` to `FILE.part-<pid>`, hashing it, and renames it to `file` when its size and
/// SHA-256 are the entry's (js/node/distro-fetch.ts:180-215). Returns the bytes.
fn download(
    agent: &ureq::Agent,
    url: &str,
    file: &Path,
    e: &Entry,
    index: &str,
    help: &str,
) -> Result<u64, String> {
    remove_stale_parts(file);
    let mut part = file.as_os_str().to_owned();
    part.push(format!(".part-{}", std::process::id()));
    let part = Part(part.into());
    let _ = std::fs::remove_file(&part.0);
    let resp = get(agent, url).map_err(|f| match f {
        Fetch::Status(m) => m,
        Fetch::Net(m) => format!("cannot download {url}: {m}; {help}"),
    })?;
    let cannot = |err: std::io::Error| format!("cannot write {}: {err}", part.0.display());
    let mut out = std::fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .mode(0o600)
        .open(&part.0)
        .map_err(cannot)?;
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
        out.write_all(&buf[..n]).map_err(cannot)?;
    }
    let sum = hex(&hash.finalize());
    if got != e.size || sum != e.sha256 {
        return Err(format!("{url}: got {got} bytes with SHA-256 {sum}, {says}"));
    }
    out.sync_all().map_err(cannot)?;
    std::fs::rename(&part.0, file)
        .map_err(|err| format!("cannot keep {}: {err}", file.display()))?;
    Ok(got)
}

/// The distro `name` of the release, as Node's `fetchDistro` (cache first: see `release_file`).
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
    use crate::testdir::TempDir;
    use crate::testhttp::{Reply, Server, img};
    use serde_json::{Value, json};
    use sha2::{Digest, Sha256};
    use std::cell::RefCell;
    use std::collections::HashMap;
    use std::fs;
    use std::os::unix::fs::PermissionsExt;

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

    fn kernel() -> Vec<u8> {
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
    fn mirror(
        change: impl FnOnce(&mut Vec<(String, Vec<u8>)>),
        replies: &[(usize, Reply)],
    ) -> Server {
        let mut files = release_files();
        change(&mut files);
        Server::files(files, replies)
    }

    /// The bytes served as `name`.
    fn served<'a>(files: &'a mut [(String, Vec<u8>)], name: &str) -> &'a mut Vec<u8> {
        &mut files.iter_mut().find(|(n, _)| n == name).unwrap().1
    }

    /// The folder of `s` as a release URL.
    fn at(s: &Server) -> Option<String> {
        Some(format!("{}/", s.origin()))
    }

    /// A lookup from `dir`, which is no checkout, with the cache in it.
    fn lk(dir: &TempDir, url: Option<String>) -> Lookup {
        Lookup {
            cwd: dir.0.clone(),
            release_url: url,
            build_tag: None,
            cache: Some(dir.cache()),
            latest: "http://127.0.0.1:1/page.json".into(),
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
    fn names(dir: &Path) -> Vec<String> {
        let mut v: Vec<String> = fs::read_dir(dir)
            .unwrap()
            .map(|e| e.unwrap().file_name().into_string().unwrap())
            .collect();
        v.sort();
        v
    }

    fn paths(s: &Server) -> Vec<String> {
        s.log().into_iter().map(|e| e.path).collect()
    }

    #[test]
    fn url_tags_match_node() {
        assert_eq!(url_tag("https://example.com/r"), "url-975b17b69242");
        assert_eq!(url_tag("https://example.com/r//"), "url-975b17b69242");
        assert_eq!(url_tag("https://example.com/r/"), "url-975b17b69242");
    }

    #[test]
    fn cache_root_order() {
        let root = |vars: &[(&str, &str)]| {
            let m: HashMap<String, String> = vars
                .iter()
                .map(|(k, v)| (k.to_string(), v.to_string()))
                .collect();
            cache_root(move |k| m.get(k).cloned(), Path::new("/c"))
        };
        let p = |s: &str| Some(PathBuf::from(s));
        let all = [
            ("UNKERNEL_CACHE_DIR", "rel"),
            ("XDG_CACHE_HOME", "/x"),
            ("HOME", "/h"),
        ];
        assert_eq!(root(&all), p("/c/rel"));
        assert_eq!(
            root(&[("UNKERNEL_CACHE_DIR", "/a"), ("HOME", "/h")]),
            p("/a")
        );
        assert_eq!(root(&all[1..]), p("/x/unkernel"));
        assert_eq!(root(&all[2..]), p("/h/.cache/unkernel"));
        // Empty is not set; a relative XDG_CACHE_HOME is ignored.
        let unset = [
            ("UNKERNEL_CACHE_DIR", ""),
            ("XDG_CACHE_HOME", "rel"),
            ("HOME", "/h"),
        ];
        assert_eq!(root(&unset), p("/h/.cache/unkernel"));
        assert_eq!(
            root(&[("XDG_CACHE_HOME", ""), ("HOME", "/h")]),
            p("/h/.cache/unkernel")
        );
        assert_eq!(root(&[("HOME", "")]), None);
        assert_eq!(root(&[]), None);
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
        // The index is kept beside the image, as Node keeps it.
        assert_eq!(
            names(&dir.cache().join(&tag)),
            ["alpine.erofs", "distros.json"]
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
        assert_eq!(s.log().len(), 4, "a request with the files in the cache");
        assert_eq!(lines.len(), 1, "{lines:?}");
        assert!(lines[0].starts_with("[host] release url-"), "{lines:?}");
        drop(s);
        assert_eq!(get().0, Ok(first));
    }

    #[test]
    fn the_latest_tag_is_read_once() {
        let (dir, s) = (TempDir::new(), mirror(|_| {}, &[]));
        let l = Lookup {
            latest: format!("{}/page.json", s.origin()),
            ..lk(&dir, None)
        };
        let (r, lines) = logged(|log| release(&l, log));
        let base = format!("{RELEASES}/download/{TAG}/");
        let want = Release {
            tag: TAG.into(),
            base: base.clone(),
            dir: dir.cache().join(TAG),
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
        assert_eq!(r.unwrap().base, format!("{RELEASES}/download/v1.2.3/"));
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

    #[test]
    fn a_stale_part_of_a_dead_process_is_removed() {
        let (dir, s) = (TempDir::new(), mirror(|_| {}, &[]));
        let l = lk(&dir, at(&s));
        let mut child = std::process::Command::new("true").spawn().unwrap();
        let dead = child.id();
        child.wait().unwrap();
        let parent = std::os::unix::process::parent_id();
        let (r, _) = with_release(&l, |r, log| {
            let part = |pid: u32| r.dir.join(format!("alpine.erofs.part-{pid}"));
            // Another image's part and a name that is no pid are left alone.
            let others = [
                r.dir.join(format!("debian.erofs.part-{dead}")),
                r.dir.join("alpine.erofs.part-x1"),
                part(parent),
            ];
            for p in others.iter().chain([&part(dead)]) {
                fs::write(p, "old").unwrap();
            }
            release_distro(&l, r, "alpine", log)?;
            assert!(!part(dead).exists());
            assert!(others.iter().all(|p| p.exists()), "{:?}", names(&r.dir));
            Ok(())
        });
        assert_eq!(r, Ok(()));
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
