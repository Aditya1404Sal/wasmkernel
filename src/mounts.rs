// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Host file systems mounted in the guest (Node's `js/core/mounts.ts`): the 9p server serves them
//! on vsock port 564, and the guest mounts each one with its own `kwbox 9p`, run through exec as
//! root. The table is on the channel loop and never waits: its execs are sessions, its deadlines
//! are the loop's, and an `Fs` it lets go goes to the Closer.

use std::collections::BTreeMap;
use std::fmt;
use std::sync::Arc;
use std::sync::atomic::{
    AtomicBool,
    Ordering::{Acquire, Relaxed, Release},
};
use std::time::{Duration, Instant};

use serde_json::{Map, Value};

use crate::chanloop::{ChanApi, LoopParts, Request};
use crate::disk::Log;
use crate::fs::Fs;
use crate::guestrun::{ExecOutcome, GuestRuns, Op, RunId};
use crate::limits::ChannelLimits;
use crate::p9::{
    ExportId, ExportOpts, ExportSave, P9_PORT, P9Server, Release as Released, StatCounters,
    json_bool, json_field, json_str, json_u32,
};
use crate::stream::{Completer, oneshot};
use crate::tty::{End, Output, SessionCode, SessionError};
use crate::vsockhost::VsockHost;

/// The guest's tools as one program.
pub(crate) const KWBOX: &str = "/usr/bin/kwbox";
/// How long a mount or an unmount may take, kwtty's start included.
const DEFAULT_TIMEOUT: Duration = Duration::from_secs(30);
/// The same for the mounts a machine starts with.
const BOOT_TIMEOUT: Duration = Duration::from_secs(120);
/// How long an unmount waits for the guest to close the 9p connection.
const CLOSE_WAIT: Duration = Duration::from_secs(2);
/// What the guest's kernel says when a path is already a mount point of another kind.
const CONFIG_9P: &str = "the guest's kernel has no 9p file system, CONFIG_9P_FS";

/// A file system to mount and where: a mount of `Machine::mount`, or one of the machine's start.
#[derive(Clone)]
pub struct MountSpec {
    pub path: String,
    pub fs: Arc<dyn Fs>,
    pub opts: MountOptions,
}

impl fmt::Debug for MountSpec {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("MountSpec")
            .field("path", &self.path)
            .field("opts", &self.opts)
            .field("fs", &"Fs")
            .finish()
    }
}

impl PartialEq for MountSpec {
    fn eq(&self, other: &MountSpec) -> bool {
        self.path == other.path && self.opts == other.opts && Arc::ptr_eq(&self.fs, &other.fs)
    }
}

/// Node's `MountOptions`.
#[derive(Clone, Debug, PartialEq)]
pub struct MountOptions {
    /// The host answers every change with EROFS, and the guest mounts it read-only.
    pub read_only: bool,
    /// How long mounting may take, kwtty's start included; None: 30 s, 120 s at boot.
    pub timeout: Option<Duration>,
    /// How long a request may take before the guest gets ETIMEDOUT; ZERO: never.
    pub request_timeout: Duration,
}

impl Default for MountOptions {
    fn default() -> MountOptions {
        MountOptions {
            read_only: false,
            timeout: None,
            request_timeout: Duration::from_secs(30),
        }
    }
}

/// Node's `MountErrorCode`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MountCode {
    /// No vsock device, or a guest kernel without 9p.
    Enodev,
    /// The guest has no kwbox.
    Enoent,
    /// The path is already a mount point, or busy at unmount.
    Ebusy,
    /// The guest path is not a directory.
    Enotdir,
    /// A bad path.
    Einval,
    /// The guest did not finish within the timeout.
    Etimedout,
    /// The kernel exited.
    Econnaborted,
    /// The guest failed otherwise; the message has its words.
    Eremote,
}

impl MountCode {
    pub fn name(&self) -> &'static str {
        match self {
            MountCode::Enodev => "ENODEV",
            MountCode::Enoent => "ENOENT",
            MountCode::Ebusy => "EBUSY",
            MountCode::Enotdir => "ENOTDIR",
            MountCode::Einval => "EINVAL",
            MountCode::Etimedout => "ETIMEDOUT",
            MountCode::Econnaborted => "ECONNABORTED",
            MountCode::Eremote => "EREMOTE",
        }
    }
}

/// Node's `MountError`.
#[derive(Clone, Debug, PartialEq)]
pub struct MountError {
    pub code: MountCode,
    pub message: String,
}

impl MountError {
    pub(crate) fn new(code: MountCode, message: impl Into<String>) -> MountError {
        MountError {
            code,
            message: message.into(),
        }
    }
}

impl fmt::Display for MountError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message)
    }
}

impl std::error::Error for MountError {}

/// What the guest asked of a mount.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct MountStats {
    pub requests: u64,
    /// Requests answered with an error.
    pub errors: u64,
    /// Payload bytes the guest read and wrote.
    pub bytes_read: u64,
    pub bytes_written: u64,
}

/// A mount, as the loop names it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) struct MountId(pub u32);

/// What a handle reads of a mount without asking the loop.
pub(crate) struct MountShared {
    /// True while the guest has it mounted (also while it unmounts).
    pub mounted: AtomicBool,
    pub stats: Arc<StatCounters>,
}

#[derive(Clone)]
pub(crate) struct MountInfo {
    pub id: MountId,
    pub path: String,
    pub shared: Arc<MountShared>,
}

/// A host file system mounted in the guest. A dropped `Mount` stays mounted.
#[derive(Clone)]
pub struct Mount {
    info: MountInfo,
    api: ChanApi,
}

impl fmt::Debug for Mount {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Mount")
            .field("path", &self.info.path)
            .field("mounted", &self.mounted())
            .finish()
    }
}

impl Mount {
    pub(crate) fn new(info: MountInfo, api: ChanApi) -> Mount {
        Mount { info, api }
    }

    /// The guest path.
    pub fn path(&self) -> &str {
        &self.info.path
    }

    /// False once it is unmounted, by `unmount` or in the guest, or the machine has ended.
    pub fn mounted(&self) -> bool {
        self.info.shared.mounted.load(Acquire)
    }

    pub fn stats(&self) -> MountStats {
        let s = &self.info.shared.stats;
        MountStats {
            requests: s.requests.load(Relaxed),
            errors: s.errors.load(Relaxed),
            bytes_read: s.bytes_read.load(Relaxed),
            bytes_written: s.bytes_written.load(Relaxed),
        }
    }

    /// Unmounts it in the guest and stops serving it; EBUSY while a guest process uses it. `None`:
    /// 30 s over the whole run.
    pub fn unmount(&self, timeout: Option<Duration>) -> Result<(), MountError> {
        let (done, result) = oneshot();
        let timeout = timeout.unwrap_or(DEFAULT_TIMEOUT);
        let id = self.info.id;
        if self.api.is_down() || !self.api.send(Request::Unmount { id, timeout, done }) {
            return Ok(());
        }
        // Lost: the loop went away with the machine, and the mount with it.
        result.wait(None).and_then(Result::ok).unwrap_or(Ok(()))
    }
}

/// `"/a//b/"` is `"/a/b"`; EINVAL for a relative path, a NUL or a comma, "..", and "/".
pub fn normalize_mount_path(path: &str) -> Result<String, MountError> {
    let bad = |what: &str| {
        let q = json_quote(path);
        MountError::new(MountCode::Einval, format!("mount path {q}: {what}"))
    };
    if !path.starts_with('/') || path.contains(['\0', ',']) {
        return Err(bad("an absolute guest path"));
    }
    let parts: Vec<&str> = path
        .split('/')
        .filter(|p| !p.is_empty() && *p != ".")
        .collect();
    if parts.contains(&"..") {
        return Err(bad("no \"..\" parts"));
    }
    if parts.is_empty() {
        let text = "mount path \"/\": not over the root";
        return Err(MountError::new(MountCode::Einval, text));
    }
    Ok(format!("/{}", parts.join("/")))
}

/// `JSON.stringify` of a string, as Node's messages quote paths.
fn json_quote(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{8}' => out.push_str("\\b"),
            '\u{c}' => out.push_str("\\f"),
            c if c < ' ' => out.push_str(&format!("\\u{:04x}", u32::from(c))),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// Whether exec, spawn and connect may run.
pub(crate) enum Gate<E = MountError> {
    Open,
    /// The machine's own mounts or commands have not all finished.
    Waiting,
    /// They finished and one failed: given once, to the calls that waited; then `Open`.
    Failed(E),
}

/// The last line of what a program printed: its stderr, else its stdout.
pub(crate) fn last_line(o: &Output) -> String {
    let text = if o.stderr.is_empty() {
        &o.stdout
    } else {
        &o.stderr
    };
    let text = String::from_utf8_lossy(text);
    text.trim().rsplit('\n').next().unwrap_or("").to_string()
}

/// `(errno N)` at the end of a line, and the line without it.
pub(crate) fn split_errno(line: &str) -> (&str, u32) {
    let parsed = line.strip_suffix(')').and_then(|l| {
        let at = l.rfind("(errno ")?;
        let n = l[at + "(errno ".len()..].parse::<u32>().ok()?;
        Some((l[..at].trim_end(), n))
    });
    parsed.unwrap_or((line, 0))
}

/// How a program that did not exit with 0 ended.
pub(crate) fn exit_text(program: &str, status: &End) -> String {
    match status {
        End::Exited(c) => format!("{program} exited with {c}"),
        End::Signaled { signal, .. } => format!("{program} exited with signal {signal}"),
        End::Closed | End::Lost => format!("{program} ended without an exit status"),
    }
}

/// Node's `mount()` mapping of a failed run of kw9p. `opened`: kwtty answered OPENED.
pub(crate) fn mount_failure(
    path: &str,
    r: &ExecOutcome,
    timeout: Duration,
    opened: bool,
    down: bool,
) -> MountError {
    let ms = timeout.as_millis();
    let exited = || {
        MountError::new(
            MountCode::Econnaborted,
            format!("mount {path}: the kernel exited"),
        )
    };
    let silent = || {
        let text = format!(
            "mount {path}: no answer from the guest's kwtty within {ms} ms (an image without kwtty, or still booting?)"
        );
        MountError::new(MountCode::Etimedout, text)
    };
    if down {
        return exited();
    }
    match r {
        ExecOutcome::Failed(e) => match e.code {
            SessionCode::Econnaborted | SessionCode::Econnreset => exited(),
            SessionCode::Etimedout => silent(),
            SessionCode::Eremote if e.message.contains(&format!("exec {KWBOX}: No such file")) => {
                let text =
                    format!("mount {path}: the guest has no {KWBOX} (a base from before kwbox)");
                MountError::new(MountCode::Enoent, text)
            }
            _ => MountError::new(MountCode::Eremote, format!("mount {path}: {}", e.message)),
        },
        ExecOutcome::Deadline if opened => {
            let text =
                format!("mount {path}: {KWBOX} did not finish within {ms} ms (it was killed)");
            MountError::new(MountCode::Etimedout, text)
        }
        ExecOutcome::Deadline => silent(),
        ExecOutcome::Output(o) => {
            let line = last_line(o);
            let (text, errno) = split_errno(&line);
            let text = text.strip_prefix("kw9p: ").unwrap_or(text);
            let what = if text.is_empty() {
                exit_text("kw9p", &o.status)
            } else {
                text.to_string()
            };
            let why = format!("mount {path}: {what}");
            match errno {
                19 => MountError::new(MountCode::Enodev, format!("{why} ({CONFIG_9P})")),
                16 => MountError::new(MountCode::Ebusy, why),
                20 => MountError::new(MountCode::Enotdir, why),
                _ => MountError::new(MountCode::Eremote, why),
            }
        }
    }
}

/// Node's `unmount()` mapping of a run of umount: Ok means the mount is gone.
pub(crate) fn umount_result(path: &str, r: &ExecOutcome) -> Result<(), MountError> {
    let fail = |code, text: &str| Err(MountError::new(code, format!("unmount {path}: {text}")));
    match r {
        ExecOutcome::Failed(e) if e.code == SessionCode::Econnaborted => Ok(()),
        ExecOutcome::Failed(e) if e.code == SessionCode::Etimedout => {
            fail(MountCode::Etimedout, &e.message)
        }
        ExecOutcome::Failed(e) => fail(MountCode::Eremote, &e.message),
        ExecOutcome::Deadline => fail(
            MountCode::Etimedout,
            "umount did not finish within its timeout (it was killed)",
        ),
        ExecOutcome::Output(o) if o.status == End::Exited(0) => Ok(()),
        ExecOutcome::Output(o) => {
            let text = if o.stderr.is_empty() {
                &o.stdout
            } else {
                &o.stderr
            };
            let text = String::from_utf8_lossy(text).trim().to_string();
            let lower = text.to_lowercase();
            let gone = ["not mounted", "invalid argument", "no such file"];
            if gone.iter().any(|g| lower.contains(g)) {
                return Ok(());
            }
            let code = if lower.contains("busy") {
                MountCode::Ebusy
            } else {
                MountCode::Eremote
            };
            let text = if text.is_empty() {
                exit_text("umount", &o.status)
            } else {
                text
            };
            fail(code, &text)
        }
    }
}

struct Unmount {
    run: RunId,
    timeout: Duration,
    done: Completer<Result<(), MountError>>,
    /// umount succeeded; until then the guest may still close the 9p connection.
    closing: Option<Instant>,
}

enum State {
    Mounting {
        run: RunId,
        timeout: Duration,
    },
    Mounted,
    Unmounting(Unmount),
    /// Unmounted while it was mounting: dropped at the next turn, its program cancelled.
    Gone(Option<RunId>),
}

struct Entry {
    info: MountInfo,
    export: ExportId,
    state: State,
    boot: bool,
    done: Option<Completer<Result<MountInfo, MountError>>>,
    read_only: bool,
}

/// The machine's own mounts while they run: how many have not finished, and how each failed.
struct Boot {
    pending: usize,
    failed: BTreeMap<u32, MountError>,
}

/// What a restore of the mounts gives (Node's `{keep, rest}`).
#[allow(dead_code)] // used by the guest channel's restore (Request::RestoreState)
pub(crate) struct Restored {
    /// The (guest port, host port) pairs of the adopted connections, which the kernel keeps.
    pub keep: Vec<(u32, u32)>,
    /// The given mounts the snapshot did not have, to mount as at a boot.
    pub rest: Vec<MountSpec>,
}

/// Why the given mounts cannot resume `saved` (Node's snapshotMountMismatch): each saved mount
/// path must be given, read-only as it was. Given mounts the snapshot lacks are no mismatch.
#[allow(dead_code)] // used by the restore's checks (D3.6 step 2)
pub(crate) fn mount_mismatch(saved: Option<&Value>, given: &[MountSpec]) -> Option<String> {
    let list = saved?.get("mounts")?.as_array()?;
    for m in list {
        let path = m.get("path").and_then(Value::as_str).unwrap_or_default();
        let read_only = m.get("readOnly").and_then(Value::as_bool).unwrap_or(false);
        let Some(g) = given.iter().find(|g| given_path(g) == path) else {
            return Some(not_given(path));
        };
        if g.opts.read_only != read_only {
            return Some(other_read_only(path, read_only));
        }
    }
    None
}

fn not_given(path: &str) -> String {
    format!(
        "the snapshot has a host file system at {path}, which this machine is not given (mounts)"
    )
}

fn other_read_only(path: &str, saved: bool) -> String {
    let not = if saved { "" } else { "not " };
    format!("the host file system at {path} is {not}read-only in the snapshot")
}

/// A given mount's path as the table keeps it, normalized (as given when it is no mount path).
fn given_path(g: &MountSpec) -> String {
    normalize_mount_path(&g.path).unwrap_or_else(|_| g.path.clone())
}

/// One mount as a snapshot keeps it (Node's MountsSnapshot entry).
struct MountSave {
    path: String,
    read_only: bool,
    export: ExportSave,
}

/// Node's MountsSnapshot, checked: its `next` and its mounts.
fn parse_mounts(v: &Value) -> Result<(u32, Vec<MountSave>), String> {
    let next = json_u32(v, "next")?;
    let list = json_field(v, "mounts")?
        .as_array()
        .ok_or("mounts: not a list")?;
    let one = |m: &Value| -> Result<MountSave, String> {
        let export = json_field(m, "export")?;
        Ok(MountSave {
            path: json_str(m, "path")?.to_string(),
            read_only: json_bool(m, "readOnly")?,
            export: ExportSave::from_json(export).map_err(|e| format!("export.{e}"))?,
        })
    };
    let mounts = list
        .iter()
        .enumerate()
        .map(|(i, m)| one(m).map_err(|e| format!("mounts[{i}].{e}")))
        .collect::<Result<_, _>>()?;
    Ok((next, mounts))
}

/// The mounts of one machine, on the channel loop: by path in the order they were made.
pub(crate) struct MountTable {
    log: Log,
    limit: usize,
    next: u32,
    entries: Vec<Entry>,
    runs: GuestRuns,
    /// The runs that ended in this turn and are not taken yet.
    finished: Vec<(RunId, ExecOutcome)>,
    boot: Option<Boot>,
    /// The boot set's first failure, until the gate gives it.
    failure: Option<MountError>,
    down: bool,
    /// The limits' fid and open-file caps, for the exports a restore serves.
    p9_fids: usize,
    p9_open_files: usize,
}

impl MountTable {
    pub(crate) fn new(limits: &ChannelLimits, log: Log, api: ChanApi) -> MountTable {
        MountTable {
            p9_fids: limits.p9_fids,
            p9_open_files: limits.p9_open_files,
            log,
            limit: limits.mounts,
            next: 1,
            entries: Vec::new(),
            runs: GuestRuns::new(api.clone()),
            finished: Vec::new(),
            boot: None,
            failure: None,
            down: false,
        }
    }

    /// At the snapshot point (Node's snapshotBusy and save): `{next, mounts:[{path, readOnly,
    /// export}]}`, None without a mount, or why the mounts cannot be saved now.
    #[allow(dead_code)] // used by the guest channel's snapshot (Request::SaveState)
    pub(crate) fn save(&self, lp: &LoopParts) -> Result<Option<Value>, String> {
        self.save_on(lp.p9, lp.host)
    }

    /// `save` on the server and the vsock end themselves.
    pub(crate) fn save_on(&self, p9: &P9Server, host: &VsockHost) -> Result<Option<Value>, String> {
        if self.boot.is_some() {
            return Err("createKernel's mounts are still being mounted".into());
        }
        for e in &self.entries {
            let path = &e.info.path;
            match &e.state {
                State::Mounted => {}
                State::Mounting { .. } => return Err(format!("{path} is being mounted")),
                State::Unmounting(_) | State::Gone(_) => {
                    return Err(format!("{path} is being unmounted"));
                }
            }
        }
        let mut mounts = Vec::new();
        for e in &self.entries {
            let path = &e.info.path;
            let export = p9
                .save_export(e.export, host)
                .map_err(|why| format!("host file system {path}: {why}"))?;
            // A mount of the options keeps the path as given; Node saves it normalized.
            let path = normalize_mount_path(path).unwrap_or_else(|_| path.clone());
            let mut m = Map::new();
            m.insert("path".into(), path.into());
            m.insert("readOnly".into(), e.read_only.into());
            m.insert("export".into(), export.to_json());
            mounts.push(Value::Object(m));
        }
        if mounts.is_empty() {
            return Ok(None);
        }
        let mut v = Map::new();
        v.insert("next".into(), p9.next().into());
        v.insert("mounts".into(), Value::Array(mounts));
        Ok(Some(Value::Object(v)))
    }

    /// A restore, before the kernel runs (Node's restore; `mount_mismatch` passed): each saved
    /// mount is served from its given file system on the connection the snapshot kept.
    #[allow(dead_code)] // used by the guest channel's restore (Request::RestoreState)
    pub(crate) fn restore(
        &mut self,
        saved: Option<&Value>,
        given: Vec<MountSpec>,
        lp: &mut LoopParts,
        now: Instant,
    ) -> Result<Restored, String> {
        let r = self.restore_on(saved, given, lp.p9, lp.host, now)?;
        if !r.keep.is_empty() {
            // Starts the Closer as add_export does, so a stuck call of these exports is logged.
            lp.let_go(Released {
                files: Vec::new(),
                fs: None,
                close: false,
            });
        }
        Ok(r)
    }

    /// `restore` on the server and the vsock end themselves; a file system it lets go leaves
    /// through the server's notes.
    pub(crate) fn restore_on(
        &mut self,
        saved: Option<&Value>,
        given: Vec<MountSpec>,
        p9: &mut P9Server,
        host: &mut VsockHost,
        now: Instant,
    ) -> Result<Restored, String> {
        let mut given: Vec<Option<MountSpec>> = given.into_iter().map(Some).collect();
        let r = self.restore_given(saved, &mut given, p9, host, now);
        let rest = given.into_iter().flatten();
        match r {
            Ok(keep) => Ok(Restored {
                keep,
                rest: rest.collect(),
            }),
            Err(e) => {
                for g in rest {
                    p9.let_go(g.fs);
                }
                Err(e)
            }
        }
    }

    /// Each saved mount served again from the given file system at its path, which it takes out
    /// of `given`; the kept (guest port, host port) pairs.
    fn restore_given(
        &mut self,
        saved: Option<&Value>,
        given: &mut [Option<MountSpec>],
        p9: &mut P9Server,
        host: &mut VsockHost,
        now: Instant,
    ) -> Result<Vec<(u32, u32)>, String> {
        let mut keep = Vec::new();
        let Some(v) = saved else {
            return Ok(keep);
        };
        let (next, mounts) = parse_mounts(v)?;
        if mounts.is_empty() {
            return Ok(keep);
        }
        p9.continue_from(next);
        for m in mounts {
            let at = given
                .iter()
                .position(|g| g.as_ref().is_some_and(|g| given_path(g) == m.path));
            let Some(g) = at.and_then(|i| given[i].take()) else {
                return Err(not_given(&m.path));
            };
            if g.opts.read_only != m.read_only {
                p9.let_go(g.fs);
                return Err(other_read_only(&m.path, m.read_only));
            }
            let conn = match host.adopt(&m.export.conn) {
                Ok(conn) => conn,
                Err(e) => {
                    p9.let_go(g.fs);
                    return Err(e.message);
                }
            };
            // The kernel's socket: guest port (the connection's remote end), host port.
            keep.push((m.export.conn.remote_port, m.export.conn.local_port));
            let opts = ExportOpts {
                read_only: m.read_only,
                timeout: g.opts.request_timeout,
                fids: self.p9_fids,
                open_files: self.p9_open_files,
            };
            let stats = Arc::new(StatCounters::default());
            let (export, _) =
                p9.restore_export(host, g.fs, opts, stats.clone(), &m.export, conn, now)?;
            let id = MountId(self.next);
            self.next = self.next.saturating_add(1);
            let shared = Arc::new(MountShared {
                mounted: AtomicBool::new(true),
                stats,
            });
            self.entries.push(Entry {
                info: MountInfo {
                    id,
                    path: m.path,
                    shared,
                },
                export,
                state: State::Mounted,
                boot: false,
                done: None,
                read_only: m.read_only,
            });
        }
        Ok(keep)
    }

    /// Serves `spec` and starts kw9p for it; `done` hears of the result (a boot mount has none).
    pub(crate) fn mount(
        &mut self,
        spec: MountSpec,
        boot: bool,
        done: Option<Completer<Result<MountInfo, MountError>>>,
        lp: &mut LoopParts,
        now: Instant,
    ) {
        let id = MountId(self.next);
        self.next = self.next.saturating_add(1);
        if boot {
            let b = self.boot.get_or_insert(Boot {
                pending: 0,
                failed: BTreeMap::new(),
            });
            b.pending += 1;
        }
        let timeout =
            spec.opts
                .timeout
                .unwrap_or(if boot { BOOT_TIMEOUT } else { DEFAULT_TIMEOUT });
        match self.start(&spec, timeout, lp, now) {
            Ok((export, run, stats)) => {
                let path = spec.path.clone();
                let read_only = spec.opts.read_only;
                let shared = Arc::new(MountShared {
                    mounted: AtomicBool::new(false),
                    stats,
                });
                let info = MountInfo { id, path, shared };
                // The export holds the file system now.
                drop(spec);
                self.entries.push(Entry {
                    info,
                    export,
                    state: State::Mounting { run, timeout },
                    boot,
                    done,
                    read_only,
                });
            }
            Err(e) => {
                // A last clone of the file system must not drop here.
                let fs = Some(spec.fs);
                lp.let_go(Released {
                    files: Vec::new(),
                    fs,
                    close: false,
                });
                self.settle_one(id, boot, Some(e.clone()));
                if let Some(d) = done {
                    d.complete(Err(e));
                }
            }
        }
    }

    /// Checks the request, serves the file system and queues kw9p's open.
    fn start(
        &mut self,
        spec: &MountSpec,
        timeout: Duration,
        lp: &mut LoopParts,
        now: Instant,
    ) -> Result<(ExportId, RunId, Arc<StatCounters>), MountError> {
        let path = normalize_mount_path(&spec.path)?;
        if self.down {
            return Err(MountError::new(
                MountCode::Econnaborted,
                "the kernel exited",
            ));
        }
        if self.entries.iter().any(|e| e.info.path == path) {
            let text = format!("{path}: already mounted by this host");
            return Err(MountError::new(MountCode::Ebusy, text));
        }
        if self.entries.len() >= self.limit {
            let text = format!("the limit of {} mounts is reached", self.limit);
            return Err(MountError::new(MountCode::Ebusy, text));
        }
        let opts = ExportOpts {
            read_only: spec.opts.read_only,
            timeout: spec.opts.request_timeout,
            fids: 0,
            open_files: 0,
        };
        let stats = Arc::new(StatCounters::default());
        let (export, name) = lp
            .add_export(spec.fs.clone(), opts, stats.clone())
            .map_err(|e| {
                let text = format!("cannot serve 9p on vsock port {P9_PORT}: {}", e.message);
                MountError::new(MountCode::Ebusy, text)
            })?;
        let mut args = vec!["9p".to_string(), name, path.clone()];
        if spec.opts.read_only {
            args.push("ro".into());
        }
        match self.runs.try_run(KWBOX, args, timeout, now) {
            Ok(run) => Ok((export, run, stats)),
            Err(text) => {
                lp.remove_export(export);
                Err(MountError::new(
                    MountCode::Einval,
                    format!("mount {path}: {text}"),
                ))
            }
        }
    }

    /// Unmounts `id` in the guest; `done` hears of the result.
    pub(crate) fn unmount(
        &mut self,
        id: MountId,
        timeout: Duration,
        done: Completer<Result<(), MountError>>,
        now: Instant,
    ) {
        let Some(at) = self.entries.iter().position(|e| e.info.id == id) else {
            return done.complete(Ok(()));
        };
        let e = &mut self.entries[at];
        let path = e.info.path.clone();
        match &e.state {
            State::Gone(_) => done.complete(Ok(())),
            State::Mounting { run, .. } => {
                let run = *run;
                e.state = State::Gone(Some(run));
                done.complete(Ok(()));
            }
            State::Unmounting(_) => {
                let text = format!("{path}: an unmount is already running");
                done.complete(Err(MountError::new(MountCode::Ebusy, text)));
            }
            State::Mounted if self.down => done.complete(Ok(())),
            State::Mounted => match self
                .runs
                .try_run("umount", vec![path.clone()], timeout, now)
            {
                Ok(run) => {
                    self.entries[at].state = State::Unmounting(Unmount {
                        run,
                        timeout,
                        done,
                        closing: None,
                    });
                }
                Err(text) => {
                    let text = format!("unmount {path}: {text}");
                    done.complete(Err(MountError::new(MountCode::Einval, text)));
                }
            },
        }
    }

    /// The mounts in the order they were made, those still mounting too.
    pub(crate) fn list(&self) -> Vec<MountInfo> {
        let live = |e: &&Entry| !matches!(e.state, State::Gone(_));
        self.entries
            .iter()
            .filter(live)
            .map(|e| e.info.clone())
            .collect()
    }

    /// An export's connection attached or ended. One that ends under a mounted mount means the
    /// guest unmounted it by hand.
    pub(crate) fn connected(&mut self, id: ExportId, up: bool, lp: &mut LoopParts) {
        if up {
            return;
        }
        let Some(at) = self
            .entries
            .iter()
            .position(|e| e.export == id && matches!(e.state, State::Mounted))
        else {
            return;
        };
        let line = format!(
            "[host] {} was unmounted in the guest",
            self.entries[at].info.path
        );
        (self.log)(&line);
        self.remove(at, lp);
    }

    /// Takes what has ended or run out; the programs to start and to cancel.
    pub(crate) fn turn(&mut self, lp: &mut LoopParts, now: Instant) -> Vec<Op> {
        self.finished = self.runs.turn(now);
        let mut at = 0;
        while at < self.entries.len() {
            if !self.step(at, lp, now) {
                at += 1;
            }
        }
        self.finished.clear();
        self.settle();
        self.runs.take_ops()
    }

    /// How `run` ended in this turn, if it did.
    fn take_finished(&mut self, run: RunId) -> Option<ExecOutcome> {
        let at = self.finished.iter().position(|(r, _)| *r == run)?;
        Some(self.finished.remove(at).1)
    }

    /// One entry's turn; true when it left the table.
    fn step(&mut self, at: usize, lp: &mut LoopParts, now: Instant) -> bool {
        let down = self.down;
        let e = &mut self.entries[at];
        let path = e.info.path.clone();
        match &mut e.state {
            State::Mounted => false,
            State::Gone(run) => {
                if let Some(run) = run.take() {
                    self.runs.cancel(run);
                }
                let (info, boot) = (e.info.clone(), e.boot);
                if let Some(d) = self.entries[at].done.take() {
                    d.complete(Ok(info.clone()));
                }
                self.remove(at, lp);
                self.settle_one(info.id, boot, None);
                true
            }
            State::Mounting { run, timeout } => {
                let (run, timeout) = (*run, *timeout);
                let Some(out) = self.take_finished(run) else {
                    return false;
                };
                let opened = self.runs.opened(run);
                let e = &mut self.entries[at];
                let ok = matches!(&out, ExecOutcome::Output(o) if o.status == End::Exited(0));
                if ok && !down {
                    e.state = State::Mounted;
                    e.info.shared.mounted.store(true, Release);
                    let info = e.info.clone();
                    let id = info.id;
                    let boot = e.boot;
                    if let Some(d) = e.done.take() {
                        d.complete(Ok(info));
                    }
                    self.settle_one(id, boot, None);
                    return false;
                }
                let err = mount_failure(&path, &out, timeout, opened, down);
                let (id, boot) = (e.info.id, e.boot);
                let done = e.done.take();
                self.remove(at, lp);
                self.settle_one(id, boot, Some(err.clone()));
                if let Some(d) = done {
                    d.complete(Err(err));
                }
                true
            }
            State::Unmounting(u) => {
                if let Some(until) = u.closing {
                    if lp.p9.connected(e.export) && now < until && !down {
                        return false;
                    }
                    return self.finish_unmount(at, lp);
                }
                let (run, timeout) = (u.run, u.timeout);
                let Some(out) = self.take_finished(run) else {
                    return false;
                };
                // The deadline's text names the timeout, which umount_result has not.
                let out = match out {
                    ExecOutcome::Deadline => {
                        let ms = timeout.as_millis();
                        let text = format!("umount did not finish within {ms} ms (it was killed)");
                        ExecOutcome::Failed(SessionError::new(SessionCode::Etimedout, text))
                    }
                    other => other,
                };
                let ran = matches!(out, ExecOutcome::Output(_));
                match umount_result(&path, &out) {
                    Err(err) => {
                        let e = &mut self.entries[at];
                        let State::Unmounting(u) = std::mem::replace(&mut e.state, State::Mounted)
                        else {
                            return false;
                        };
                        u.done.complete(Err(err));
                        false
                    }
                    Ok(()) if ran && !down => {
                        if let State::Unmounting(u) = &mut self.entries[at].state {
                            u.closing = Some(now.checked_add(CLOSE_WAIT).unwrap_or(now));
                        }
                        false
                    }
                    Ok(()) => self.finish_unmount(at, lp),
                }
            }
        }
    }

    /// The unmount is over: the export goes and the caller hears Ok.
    fn finish_unmount(&mut self, at: usize, lp: &mut LoopParts) -> bool {
        let done = match std::mem::replace(&mut self.entries[at].state, State::Mounted) {
            State::Unmounting(u) => Some(u.done),
            _ => None,
        };
        self.remove(at, lp);
        if let Some(d) = done {
            d.complete(Ok(()));
        }
        true
    }

    /// Drops the entry: its path is free, its export is removed, its handle reads unmounted.
    fn remove(&mut self, at: usize, lp: &mut LoopParts) {
        let e = self.entries.remove(at);
        e.info.shared.mounted.store(false, Release);
        lp.remove_export(e.export);
    }

    /// One boot mount has finished (failed with `err`, or not).
    fn settle_one(&mut self, id: MountId, boot: bool, err: Option<MountError>) {
        let Some(b) = self.boot.as_mut().filter(|_| boot) else {
            return;
        };
        b.pending = b.pending.saturating_sub(1);
        if let Some(e) = err {
            b.failed.insert(id.0, e);
        }
    }

    /// When every boot mount has finished, each failure is logged and the first is kept for the
    /// gate. Run after the mounts were all made, so a mount that fails at once does not end the set.
    fn settle(&mut self) {
        if self.boot.as_ref().is_none_or(|b| b.pending > 0) {
            return;
        }
        let Some(b) = self.boot.take() else {
            return;
        };
        for e in b.failed.values() {
            (self.log)(&format!("[host] {}", e.message));
        }
        self.failure = b.failed.into_values().next();
    }

    pub(crate) fn next_deadline(&self) -> Option<Instant> {
        let at = |e: &Entry| match &e.state {
            State::Unmounting(Unmount {
                closing: Some(until),
                ..
            }) => Some(*until),
            State::Gone(_) => Some(Instant::now()),
            _ => None,
        };
        let entries = self.entries.iter().filter_map(at).min();
        [entries, self.runs.next_deadline()]
            .into_iter()
            .flatten()
            .min()
    }

    pub(crate) fn gate(&mut self) -> Gate {
        if self.boot.is_some() {
            return Gate::Waiting;
        }
        match self.failure.take() {
            Some(e) => Gate::Failed(e),
            None => Gate::Open,
        }
    }

    /// The machine ended: every pending mount fails, every unmount is done, every mount is gone.
    pub(crate) fn shutdown(&mut self, lp: &mut LoopParts) {
        self.down = true;
        for e in std::mem::take(&mut self.entries) {
            e.info.shared.mounted.store(false, Release);
            let path = &e.info.path;
            if let Some(d) = e.done {
                let text = format!("mount {path}: the kernel exited");
                d.complete(Err(MountError::new(MountCode::Econnaborted, text)));
            }
            if let State::Unmounting(u) = e.state {
                u.done.complete(Ok(()));
            }
            lp.remove_export(e.export);
        }
        self.boot = None;
        self.runs.shutdown();
    }
}

#[cfg(test)]
mod tests {
    use std::io::Read as _;
    use std::time::Duration;

    use super::*;
    use crate::api::{Command, Machine};
    use crate::console::{Control, Exit};
    use crate::machine::Options;
    use crate::machine::tests::{Sink, lookup};
    use crate::memfs::MemFs;
    use crate::testdir::TempDir;
    use crate::vsock::Vsock;

    const SEC: Duration = Duration::from_secs(1);

    fn err(code: MountCode, message: &str) -> MountError {
        MountError::new(code, message)
    }

    #[test]
    fn normalize_mount_path_is_nodes() {
        let ok = |p: &str| normalize_mount_path(p).expect("a path");
        assert_eq!(ok("/mnt//host/"), "/mnt/host");
        assert_eq!(ok("/a/./b"), "/a/b");
        let einval = |p: &str, text: &str| {
            let want = err(MountCode::Einval, text);
            assert_eq!(normalize_mount_path(p), Err(want), "{p:?}");
        };
        einval("mnt", "mount path \"mnt\": an absolute guest path");
        einval("", "mount path \"\": an absolute guest path");
        einval("/a,b", "mount path \"/a,b\": an absolute guest path");
        einval("/a\0b", "mount path \"/a\\u0000b\": an absolute guest path");
        einval("/a/../b", "mount path \"/a/../b\": no \"..\" parts");
        einval("/", "mount path \"/\": not over the root");
        einval("//./", "mount path \"/\": not over the root");
    }

    fn output(stdout: &str, stderr: &str, status: End) -> ExecOutcome {
        ExecOutcome::Output(Output {
            stdout: stdout.into(),
            stderr: stderr.into(),
            status,
        })
    }

    fn failed(code: SessionCode, message: &str) -> ExecOutcome {
        ExecOutcome::Failed(SessionError::new(code, message))
    }

    #[test]
    fn kw9p_failures_map_as_node() {
        let t30 = 30 * SEC;
        let map =
            |r: &ExecOutcome, opened: bool, down: bool| mount_failure("/m", r, t30, opened, down);
        let line = |n: u32, what: &str| format!("kw9p: mount /m: {what} (errno {n})\n");
        let exit1 = |text: String| output("", &text, End::Exited(1));
        let got = map(&exit1(line(19, "No such device")), true, false);
        let text = "mount /m: mount /m: No such device (the guest's kernel has no 9p file system, CONFIG_9P_FS)";
        assert_eq!(got, err(MountCode::Enodev, text));
        let got = map(&exit1(line(16, "Device or resource busy")), true, false);
        assert_eq!(got.code, MountCode::Ebusy);
        assert_eq!(got.message, "mount /m: mount /m: Device or resource busy");
        let got = map(&exit1(line(20, "Not a directory")), true, false);
        assert_eq!(got.code, MountCode::Enotdir);
        let got = map(&exit1(line(5, "Input/output error")), true, false);
        assert_eq!(got.code, MountCode::Eremote);
        // The last line of stderr; stdout when stderr is empty.
        let two = output(
            "",
            "noise\nkw9p: mount /m: Not a directory (errno 20)\n",
            End::Exited(1),
        );
        assert_eq!(map(&two, true, false).code, MountCode::Enotdir);
        let out = output(
            "kw9p: mount /m: Not a directory (errno 20)\n",
            "",
            End::Exited(1),
        );
        assert_eq!(map(&out, true, false).code, MountCode::Enotdir);
        let quiet = output("", "", End::Exited(1));
        assert_eq!(
            map(&quiet, true, false),
            err(MountCode::Eremote, "mount /m: kw9p exited with 1")
        );
        let killed = output(
            "",
            "",
            End::Signaled {
                signal: 9,
                core_dumped: false,
            },
        );
        let want = err(MountCode::Eremote, "mount /m: kw9p exited with signal 9");
        assert_eq!(map(&killed, true, false), want);
        let gone = err(MountCode::Econnaborted, "mount /m: the kernel exited");
        assert_eq!(
            map(&failed(SessionCode::Econnreset, "x"), false, false),
            gone
        );
        let silent = "mount /m: no answer from the guest's kwtty within 30000 ms (an image without kwtty, or still booting?)";
        let timed = failed(SessionCode::Etimedout, "kwtty: timed out");
        assert_eq!(map(&timed, false, false), err(MountCode::Etimedout, silent));
        assert_eq!(
            map(&ExecOutcome::Deadline, false, false),
            err(MountCode::Etimedout, silent)
        );
        let killed = "mount /m: /usr/bin/kwbox did not finish within 30000 ms (it was killed)";
        assert_eq!(
            map(&ExecOutcome::Deadline, true, false),
            err(MountCode::Etimedout, killed)
        );
        let no_box = failed(
            SessionCode::Eremote,
            "kwtty: exec /usr/bin/kwbox: No such file or directory",
        );
        let text = "mount /m: the guest has no /usr/bin/kwbox (a base from before kwbox)";
        assert_eq!(map(&no_box, true, false), err(MountCode::Enoent, text));
        let other = failed(SessionCode::Eremote, "kwtty: boom");
        assert_eq!(
            map(&other, true, false),
            err(MountCode::Eremote, "mount /m: kwtty: boom")
        );
        assert_eq!(map(&other, true, true), gone);
        assert_eq!(map(&ExecOutcome::Deadline, true, true), gone);
    }

    #[test]
    fn umount_results_map_as_node() {
        let run = |stdout: &str, stderr: &str, code: u8| {
            umount_result("/m", &output(stdout, stderr, End::Exited(code)))
        };
        let busy = run("", "umount: can't unmount /m: Resource busy", 1);
        let text = "unmount /m: umount: can't unmount /m: Resource busy";
        assert_eq!(busy, Err(err(MountCode::Ebusy, text)));
        assert_eq!(run("", "umount: /m: not mounted", 1), Ok(()));
        assert_eq!(run("", "umount: /m: Invalid argument", 1), Ok(()));
        assert_eq!(run("", "umount: /m: No such file or directory", 1), Ok(()));
        assert_eq!(run("", "", 0), Ok(()));
        assert_eq!(
            run("", "x", 1),
            Err(err(MountCode::Eremote, "unmount /m: x"))
        );
        let empty = Err(err(MountCode::Eremote, "unmount /m: umount exited with 1"));
        assert_eq!(run("", "", 1), empty);
        let timed = failed(SessionCode::Etimedout, "kwtty: no answer");
        let want = err(MountCode::Etimedout, "unmount /m: kwtty: no answer");
        assert_eq!(umount_result("/m", &timed), Err(want));
        assert_eq!(
            umount_result("/m", &failed(SessionCode::Econnaborted, "x")),
            Ok(())
        );
        let other = failed(SessionCode::Eremote, "kwtty: boom");
        let want = err(MountCode::Eremote, "unmount /m: kwtty: boom");
        assert_eq!(umount_result("/m", &other), Err(want));
    }

    /// A machine on the kernel that `UNKERNEL_TEST_KERNEL` names, with the base initramfs and
    /// `vsock`; None, with the skip line, without that variable.
    fn real_machine(vsock: Vsock) -> Option<(Machine, TempDir)> {
        let Some(k) = std::env::var_os("UNKERNEL_TEST_KERNEL") else {
            eprintln!("skipped: set UNKERNEL_TEST_KERNEL");
            return None;
        };
        let dir = TempDir::new();
        let opts = Options {
            kernel: Some(k.into()),
            cache_dir: Some(dir.cache()),
            vsock: Some(vsock),
            ..Options::default()
        };
        let (control, sink) = (Control::new(), Sink::default());
        let (out, log) = (Box::new(sink.clone()), Box::new(sink));
        let m = Machine::start_in(opts.clone(), lookup(&opts), control, out, log);
        Some((m.expect("the machine starts"), dir))
    }

    fn stop(m: &Machine) {
        let exit = Exit {
            code: 124,
            reason: "test".into(),
        };
        assert_eq!(m.stop(exit.clone()), exit);
    }

    fn host_fs(files: &[(&str, &str)]) -> Arc<dyn Fs> {
        let fs = MemFs::new();
        for (path, text) in files {
            fs.write_file(path, *text).unwrap();
        }
        Arc::new(fs)
    }

    fn text(o: &Output) -> String {
        String::from_utf8_lossy(&o.stdout).into_owned()
    }

    #[test]
    fn mounts_on_the_real_kernel() {
        let Some((m, _dir)) = real_machine(Vsock::closed()) else {
            return;
        };
        // The first call waits for the boot and kwtty.
        let up = m.exec(&Command::new("true").open_timeout(60 * SEC));
        assert_eq!(up.map(|o| o.status), Ok(End::Exited(0)), "kwtty answers");
        let opts = MountOptions::default();
        let mount = m.mount("/m", host_fs(&[("/a.txt", "host\n")]), &opts);
        let mount = mount.expect("a mount");
        let cat = m.exec(&Command::new("cat").arg("/m/a.txt")).expect("cat");
        assert_eq!(text(&cat), "host\n");
        let grep = Command::new("grep").args(["-F", " 9p ", "/proc/mounts"]);
        let mounts = text(&m.exec(&grep).expect("grep"));
        assert!(mounts.contains("kw9p:fs1 /m 9p"), "{mounts}");
        let e = m.mount("/etc/passwd", host_fs(&[]), &opts).unwrap_err();
        assert_eq!(e.code, MountCode::Enotdir, "{e}");
        let e = m.mount("/proc", host_fs(&[]), &opts).unwrap_err();
        assert_eq!(e.code, MountCode::Ebusy, "{e}");
        assert!(e.message.contains("already a mount point"), "{e}");
        let sh = Command::new("sh").args(["-c", "cd /m && echo in && read _; true"]);
        let mut p = m.spawn(&sh).expect("a shell");
        let mut seen = Vec::new();
        let out = p.stdout.as_mut().expect("stdout");
        let mut byte = [0u8; 1];
        while !seen.ends_with(b"in\n") {
            assert_eq!(out.read(&mut byte).expect("the shell's output"), 1);
            seen.push(byte[0]);
        }
        let e = mount.unmount(None).unwrap_err();
        assert_eq!(e.code, MountCode::Ebusy, "{e}");
        assert!(mount.mounted());
        drop(p.stdin.take());
        assert_eq!(p.wait(), Ok(End::Exited(0)));
        assert_eq!(mount.unmount(None), Ok(()));
        assert!(!mount.mounted());
        stop(&m);
    }

    #[test]
    fn boot_mounts_and_the_gate_on_the_real_kernel() {
        let spec = MountSpec {
            path: "/b".into(),
            fs: host_fs(&[("/g.txt", "good")]),
            opts: MountOptions::default(),
        };
        let vsock = Vsock {
            mounts: vec![spec],
            ..Vsock::closed()
        };
        let Some((m, _dir)) = real_machine(vsock) else {
            return;
        };
        // No wait of its own: the call holds until the boot mount has finished.
        let cat = Command::new("cat").arg("/b/g.txt").open_timeout(120 * SEC);
        assert_eq!(text(&m.exec(&cat).expect("cat")), "good");
        assert!(m.mounts()[0].mounted());
        stop(&m);
    }
}

#[cfg(test)]
mod snapshot_tests {
    use std::collections::BTreeSet;

    use serde_json::json;

    use super::*;
    use crate::chanloop::ChanLoop;
    use crate::console::Control;
    use crate::memfs::{MemFs, RmOptions};
    use crate::p9test::{P9Client, P9Rig, RunMode};
    use crate::vsockhost::CONN_KEYS;
    use crate::vsocktest::{GuestSock, kept_log};

    /// What Node's MountTable.save gives for one mount at /mnt/h, made by
    /// unkernel-cmp/item6/tools/task5/dump-export.ts: an open file, a file the guest unlinked
    /// while open, a fid deep in the tree and a directory listing being read.
    const NODE_MOUNTS: &str = r#"{"next":2,"mounts":[{"path":"/mnt/h","readOnly":false,"export":{"name":"fs1","conn":{"localPort":564,"remotePort":4000,"rxCnt":278,"fwdCnt":278,"sentFwd":278,"peerBufAlloc":1048576,"peerFwdCnt":296,"txCnt":311},"msize":131072,"fids":[{"fid":0,"path":"/","type":"dir"},{"fid":1,"path":"/keep.txt","type":"file","open":{"read":true,"write":true,"append":false,"ino":"2"}},{"fid":2,"path":"/orphan.txt","type":"file","orphan":true,"gone":true},{"fid":3,"path":"/sub/deep/f","type":"file"},{"fid":4,"path":"/dir","type":"dir","dir":[{"name":".","type":"dir"},{"name":"..","type":"dir"},{"name":"a","type":"file","ino":"5"},{"name":"b","type":"file","ino":"6"},{"name":"c","type":"file","ino":"7"},{"name":"d","type":"file","ino":"8"}]}]}}]}"#;

    /// The file system Node's file was saved over, its inode numbers as in Node's MemoryFs.
    fn node_fs() -> MemFs {
        let fs = MemFs::new();
        fs.write_file("/keep.txt", "kept").unwrap();
        fs.write_file("/orphan.txt", "o").unwrap();
        for (name, data) in [("a", "1"), ("b", "2"), ("c", "3"), ("d", "4")] {
            fs.write_file(&format!("/dir/{name}"), data).unwrap();
        }
        fs.write_file("/sub/deep/f", "x").unwrap();
        fs.rm("/orphan.txt", RmOptions::default()).unwrap();
        fs
    }

    fn spec(path: &str, read_only: bool, fs: Arc<dyn Fs>) -> MountSpec {
        MountSpec {
            path: path.to_string(),
            fs,
            opts: MountOptions {
                read_only,
                ..MountOptions::default()
            },
        }
    }

    fn mem_spec(path: &str, read_only: bool) -> MountSpec {
        spec(path, read_only, Arc::new(MemFs::new()))
    }

    /// A table on a loop of its own (kept alive with it); the tests drive its server by hand.
    fn table() -> (MountTable, ChanLoop) {
        let limits = ChannelLimits::closed();
        let (log, _) = kept_log();
        let (lp, _, api) = ChanLoop::new(&limits, Control::new(), log.clone()).unwrap();
        (MountTable::new(&limits.clamped(), log, api), lp)
    }

    fn keys(v: &Value) -> BTreeSet<String> {
        v.as_object().expect("an object").keys().cloned().collect()
    }

    fn set(names: &[&str]) -> BTreeSet<String> {
        names.iter().map(|s| s.to_string()).collect()
    }

    #[test]
    fn mount_mismatch_follows_node() {
        let saved = json!({"next": 3, "mounts": [
            {"path": "/mnt/a", "readOnly": false, "export": {}},
            {"path": "/mnt/b", "readOnly": true, "export": {}},
        ]});
        let given = [mem_spec("/mnt/a", false), mem_spec("/mnt/b", true)];
        assert_eq!(mount_mismatch(Some(&saved), &given), None);
        let more = [
            mem_spec("/mnt/c", false),
            mem_spec("/mnt/a/", false),
            mem_spec("/mnt/b", true),
        ];
        assert_eq!(
            mount_mismatch(Some(&saved), &more),
            None,
            "extra mounts are mounted as at a boot; paths compare normalized"
        );
        assert_eq!(
            mount_mismatch(Some(&saved), &[mem_spec("/mnt/b", true)]).as_deref(),
            Some(
                "the snapshot has a host file system at /mnt/a, which this machine is not given (mounts)"
            )
        );
        assert_eq!(
            mount_mismatch(
                Some(&saved),
                &[mem_spec("/mnt/a", true), mem_spec("/mnt/b", true)]
            )
            .as_deref(),
            Some("the host file system at /mnt/a is not read-only in the snapshot")
        );
        assert_eq!(
            mount_mismatch(
                Some(&saved),
                &[mem_spec("/mnt/a", false), mem_spec("/mnt/b", false)]
            )
            .as_deref(),
            Some("the host file system at /mnt/b is read-only in the snapshot")
        );
        assert_eq!(mount_mismatch(None, &[]), None);
        assert_eq!(mount_mismatch(None, &[mem_spec("/mnt/c", false)]), None);
    }

    #[test]
    fn the_saved_json_has_nodes_keys() {
        let node: Value = serde_json::from_str(NODE_MOUNTS).unwrap();
        let fs = node_fs();
        let mut rig = P9Rig::new(RunMode::Inline);
        let (mut t, _lp) = table();
        let given = vec![
            mem_spec("/mnt/x", false),
            spec("/mnt/h", false, Arc::new(fs.clone())),
        ];
        let r = t
            .restore_on(Some(&node), given, &mut rig.srv, &mut rig.w.host, rig.w.now)
            .expect("Node's mounts restore here");
        rig.settle();
        assert_eq!(r.keep, [(4000, 564)], "(guest port, host port)");
        let rest: Vec<&str> = r.rest.iter().map(|s| s.path.as_str()).collect();
        assert_eq!(rest, ["/mnt/x"]);
        let list = t.list();
        assert_eq!(list.len(), 1);
        assert_eq!(list[0].path, "/mnt/h");
        assert!(list[0].shared.mounted.load(Acquire));

        let again = t
            .save_on(&rig.srv, &rig.w.host)
            .expect("quiet")
            .expect("a mount");
        assert_eq!(again, node, "Node's file saves here as it was");
        let m = &again["mounts"][0];
        assert_eq!(keys(m), set(&["path", "readOnly", "export"]));
        assert_eq!(keys(&m["export"]), set(&["name", "conn", "msize", "fids"]));
        assert_eq!(keys(&m["export"]["conn"]), set(&CONN_KEYS));
        let fid_keys = set(&["fid", "path", "type", "open", "orphan", "gone", "dir"]);
        for f in m["export"]["fids"].as_array().unwrap() {
            assert!(keys(f).is_subset(&fid_keys), "{f}");
        }
        let open = &m["export"]["fids"][1]["open"];
        assert_eq!(keys(open), set(&["read", "write", "append", "ino"]));
        assert_eq!(open["ino"], "2", "a decimal string, as Node's bigint");
        for e in m["export"]["fids"][4]["dir"].as_array().unwrap() {
            assert!(
                keys(e).is_subset(&set(&["name", "type", "ino", "dev"])),
                "{e}"
            );
        }
        assert_eq!(t.save_on(&rig.srv, &rig.w.host), Ok(Some(node)));

        // Node's guest goes on: its socket's counters are the other side of the saved ones.
        let conn = &again["mounts"][0]["export"]["conn"];
        let n = |k: &str| conn[k].as_u64().unwrap() as u32;
        let mut g = GuestSock::new(4000, 564);
        g.established = true;
        g.buf_alloc = n("peerBufAlloc");
        g.tx_cnt = n("rxCnt");
        g.fwd_cnt = n("peerFwdCnt");
        g.peer_buf_alloc = 262_144;
        g.peer_fwd_cnt = n("sentFwd");
        let mut c = P9Client::new(g);
        assert_eq!(
            c.read(&mut rig, 1, 0, 64).unwrap(),
            b"kept",
            "Node's open file"
        );
        assert_eq!(c.write(&mut rig, 1, 4, b"+more"), Ok(5));
        assert_eq!(fs.read_file("/keep.txt").unwrap(), b"kept+more");
        assert_eq!(c.read(&mut rig, 2, 0, 1), Err(116), "Node's orphan");
        let rest = c.readdir(&mut rig, 4, 2, 8192).unwrap();
        let names: Vec<&str> = rest.iter().map(|e| e.name.as_str()).collect();
        assert_eq!(names, ["a", "b", "c", "d"], "Node's listing goes on");
        assert!(c.walk(&mut rig, 3, &[] as &[&str]).is_ok());
        assert!(!c.g.was_reset);
    }

    #[test]
    fn a_table_without_mounts_saves_none_and_restores_nothing() {
        let mut rig = P9Rig::new(RunMode::Inline);
        let (mut t, _lp) = table();
        assert_eq!(t.save_on(&rig.srv, &rig.w.host), Ok(None));
        let given = vec![mem_spec("/mnt/x", true)];
        let r = t
            .restore_on(None, given, &mut rig.srv, &mut rig.w.host, rig.w.now)
            .unwrap();
        assert!(r.keep.is_empty());
        assert_eq!(r.rest.len(), 1);
        let bad = json!({"next": 2, "mounts": [{"path": "/mnt/x", "readOnly": true, "export": {"name": "fs1"}}]});
        let given = vec![mem_spec("/mnt/x", true)];
        let e = t
            .restore_on(Some(&bad), given, &mut rig.srv, &mut rig.w.host, rig.w.now)
            .err()
            .expect("a cut-short export is refused");
        assert!(e.starts_with("mounts[0].export.conn"), "{e}");
        rig.settle();
        assert_eq!(
            rig.released.len(),
            1,
            "the given file system went to the Closer"
        );
        assert!(t.list().is_empty());
    }
}
