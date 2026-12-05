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

use crate::chanloop::{ChanApi, LoopParts, Request, SessionKey};
use crate::disk::Log;
use crate::fs::Fs;
use crate::limits::ChannelLimits;
use crate::p9::{ExportId, ExportOpts, P9_PORT, Release as Released, StatCounters};
use crate::stream::{Completer, Lost, Waiter, oneshot};
use crate::tty::{
    Cmd, End, Ends, Exec, ExecResult, OpenOpts, OpenSpec, Opening, Output, PIPES_SIZE, SessionCode,
    SessionError, TTY_PORT, User, kernel_gone,
};

/// The guest's tools as one program.
const KWBOX: &str = "/usr/bin/kwbox";
/// How long a mount or an unmount may take, kwtty's start included.
const DEFAULT_TIMEOUT: Duration = Duration::from_secs(30);
/// The same for the mounts a machine starts with.
const BOOT_TIMEOUT: Duration = Duration::from_secs(120);
/// How long an unmount waits for the guest to close the 9p connection.
const CLOSE_WAIT: Duration = Duration::from_secs(2);
/// kw9p and umount print one line.
const OUTPUT_CAP: usize = 65_536;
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

/// What the loop does for the table: a session to open, or a command to one.
pub(crate) enum Op {
    Open(SessionKey, OpenSpec, Box<Ends>),
    Cmd(SessionKey, Cmd),
}

/// Whether exec, spawn and connect may run.
pub(crate) enum Gate {
    Open,
    /// The machine's own mounts have not all finished.
    Waiting,
    /// They finished and one failed: given once, to the calls that waited; then `Open`.
    Failed(MountError),
}

/// How a run of kwbox or umount ended.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum ExecOutcome {
    Output(Output),
    Failed(SessionError),
    /// The table's own deadline passed; the program got `Cmd::Cancel`.
    Deadline,
}

/// The last line of what a program printed: its stderr, else its stdout.
fn last_line(o: &Output) -> String {
    let text = if o.stderr.is_empty() {
        &o.stdout
    } else {
        &o.stderr
    };
    let text = String::from_utf8_lossy(text);
    text.trim().rsplit('\n').next().unwrap_or("").to_string()
}

/// `(errno N)` at the end of a line, and the line without it.
fn split_errno(line: &str) -> (&str, u32) {
    let parsed = line.strip_suffix(')').and_then(|l| {
        let at = l.rfind("(errno ")?;
        let n = l[at + "(errno ".len()..].parse::<u32>().ok()?;
        Some((l[..at].trim_end(), n))
    });
    parsed.unwrap_or((line, 0))
}

/// How a program that did not exit with 0 ended.
fn exit_text(program: &str, status: &End) -> String {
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

/// A program of the table's, run through exec, with its results.
struct Run {
    key: SessionKey,
    opened: Waiter<Result<Opening, SessionError>>,
    result: Waiter<ExecResult>,
    timeout: Duration,
    /// Over the whole run, from the request; None past the clock's range.
    deadline: Option<Instant>,
}

impl Run {
    /// How it ended, if it has or its deadline passed (then it must be cancelled).
    fn check(&self, now: Instant) -> Option<(ExecOutcome, bool)> {
        let ended = |o| Some((o, false));
        match self.result.peek() {
            Some(Ok(Ok(o))) => return ended(ExecOutcome::Output(o)),
            Some(Ok(Err(e))) => return ended(ExecOutcome::Failed(e)),
            Some(Err(Lost)) => return ended(ExecOutcome::Failed(kernel_gone())),
            None => {}
        }
        match self.deadline {
            Some(d) if now >= d => Some((ExecOutcome::Deadline, true)),
            _ => None,
        }
    }

    fn opened(&self) -> bool {
        matches!(self.opened.peek(), Some(Ok(Ok(_))))
    }
}

struct Unmount {
    run: Run,
    done: Completer<Result<(), MountError>>,
    /// umount succeeded; until then the guest may still close the 9p connection.
    closing: Option<Instant>,
}

enum State {
    Mounting(Run),
    Mounted,
    Unmounting(Unmount),
    /// Unmounted while it was mounting: dropped at the next turn, its program cancelled.
    Gone(Option<SessionKey>),
}

struct Entry {
    info: MountInfo,
    export: ExportId,
    state: State,
    boot: bool,
    done: Option<Completer<Result<MountInfo, MountError>>>,
}

/// The machine's own mounts while they run: how many have not finished, and how each failed.
struct Boot {
    pending: usize,
    failed: BTreeMap<u32, MountError>,
}

/// The mounts of one machine, on the channel loop: by path in the order they were made.
pub(crate) struct MountTable {
    api: ChanApi,
    log: Log,
    limit: usize,
    next: u32,
    entries: Vec<Entry>,
    ops: Vec<Op>,
    boot: Option<Boot>,
    /// The boot set's first failure, until the gate gives it.
    failure: Option<MountError>,
    down: bool,
}

impl MountTable {
    pub(crate) fn new(limits: &ChannelLimits, log: Log, api: ChanApi) -> MountTable {
        MountTable {
            api,
            log,
            limit: limits.mounts,
            next: 1,
            entries: Vec::new(),
            ops: Vec::new(),
            boot: None,
            failure: None,
            down: false,
        }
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
                    state: State::Mounting(run),
                    boot,
                    done,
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
    ) -> Result<(ExportId, Run, Arc<StatCounters>), MountError> {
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
        match self.exec(KWBOX, args, timeout, now) {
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

    /// Queues the open of `program` as root on pipes, with the table's own results and deadline.
    fn exec(
        &mut self,
        program: &str,
        args: Vec<String>,
        timeout: Duration,
        now: Instant,
    ) -> Result<Run, String> {
        let root = User::Name("root".into());
        let opts = OpenOpts {
            size: PIPES_SIZE,
            term: None,
            env: &[],
            file: Some(program),
            args: &args,
            cwd: None,
            pipes: true,
            connect: None,
            user: Some(&root),
            detach: None,
        };
        let exec = Exec {
            cap: OUTPUT_CAP,
            run_timeout: None,
        };
        let spec = OpenSpec::open(&opts, TTY_PORT, timeout, Some(exec))?;
        let (mut ends, result, _) = Ends::exec(Vec::new(), OUTPUT_CAP);
        let (opened_c, opened) = oneshot();
        ends.opened = opened_c;
        let key = self.api.next_key();
        self.ops.push(Op::Open(key, spec, Box::new(ends)));
        Ok(Run {
            key,
            opened,
            result,
            timeout,
            deadline: now.checked_add(timeout),
        })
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
            State::Mounting(run) => {
                let key = run.key;
                e.state = State::Gone(Some(key));
                done.complete(Ok(()));
            }
            State::Unmounting(_) => {
                let text = format!("{path}: an unmount is already running");
                done.complete(Err(MountError::new(MountCode::Ebusy, text)));
            }
            State::Mounted if self.down => done.complete(Ok(())),
            State::Mounted => match self.exec("umount", vec![path.clone()], timeout, now) {
                Ok(run) => {
                    self.entries[at].state = State::Unmounting(Unmount {
                        run,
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
        let mut at = 0;
        while at < self.entries.len() {
            if !self.step(at, lp, now) {
                at += 1;
            }
        }
        self.settle();
        std::mem::take(&mut self.ops)
    }

    /// One entry's turn; true when it left the table.
    fn step(&mut self, at: usize, lp: &mut LoopParts, now: Instant) -> bool {
        let down = self.down;
        let e = &mut self.entries[at];
        let path = e.info.path.clone();
        match &mut e.state {
            State::Mounted => false,
            State::Gone(key) => {
                if let Some(key) = key.take() {
                    self.ops.push(Op::Cmd(key, Cmd::Cancel));
                }
                let (info, boot) = (e.info.clone(), e.boot);
                if let Some(d) = self.entries[at].done.take() {
                    d.complete(Ok(info.clone()));
                }
                self.remove(at, lp);
                self.settle_one(info.id, boot, None);
                true
            }
            State::Mounting(run) => {
                let Some((out, cancel)) = run.check(now) else {
                    return false;
                };
                if cancel {
                    self.ops.push(Op::Cmd(run.key, Cmd::Cancel));
                }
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
                let err = mount_failure(&path, &out, run.timeout, run.opened(), down);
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
                let Some((out, cancel)) = u.run.check(now) else {
                    return false;
                };
                if cancel {
                    self.ops.push(Op::Cmd(u.run.key, Cmd::Cancel));
                }
                // The deadline's text names the timeout, which umount_result has not.
                let out = match out {
                    ExecOutcome::Deadline => {
                        let ms = u.run.timeout.as_millis();
                        let text = format!("umount did not finish within {ms} ms (it was killed)");
                        ExecOutcome::Failed(SessionError::new(SessionCode::Etimedout, text))
                    }
                    other => other,
                };
                let ran = matches!(out, ExecOutcome::Output(_));
                match umount_result(&path, &out) {
                    Err(err) => {
                        let State::Unmounting(u) = std::mem::replace(&mut e.state, State::Mounted)
                        else {
                            return false;
                        };
                        u.done.complete(Err(err));
                        false
                    }
                    Ok(()) if ran && !down => {
                        u.closing = Some(now.checked_add(CLOSE_WAIT).unwrap_or(now));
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
            State::Mounting(run) => run.deadline,
            State::Unmounting(u) => u.closing.or(u.run.deadline),
            State::Mounted => None,
            State::Gone(_) => Some(Instant::now()),
        };
        self.entries.iter().filter_map(at).min()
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
        self.ops.clear();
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
