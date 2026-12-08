// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Programs the host runs in the guest as root (Node's `guestRun`): kwtty exec on pipes with one
//! deadline over the whole run. The tables of mounts and of host commands own one each; it never
//! waits: its sessions are the loop's, and the loop starts and cancels them from `take_ops`.

use std::time::{Duration, Instant};

use crate::chanloop::{ChanApi, SessionKey};
use crate::stream::{Lost, Waiter, oneshot};
use crate::tty::{
    Cmd, Ends, Exec, ExecResult, OpenOpts, OpenSpec, Opening, Output, PIPES_SIZE, SessionCode,
    SessionError, TTY_PORT, User, kernel_gone,
};

/// What a program's stdout and stderr hold, each: the tools print one line.
const OUTPUT_CAP: usize = 65_536;

/// What the loop does for a table: a session to open, or a command to one.
pub(crate) enum Op {
    Open(SessionKey, OpenSpec, Box<Ends>),
    Cmd(SessionKey, Cmd),
}

/// How a run ended.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum ExecOutcome {
    Output(Output),
    Failed(SessionError),
    /// The deadline passed; the program got `Cmd::Cancel`.
    Deadline,
}

/// A run's name in its `GuestRuns`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct RunId(u32);

struct Run {
    id: RunId,
    key: SessionKey,
    opened: Waiter<Result<Opening, SessionError>>,
    result: Waiter<ExecResult>,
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

/// The programs one table runs.
pub(crate) struct GuestRuns {
    api: ChanApi,
    next: u32,
    runs: Vec<Run>,
    ops: Vec<Op>,
    /// Whether each run of the last `turn` had been opened.
    ended: Vec<(RunId, bool)>,
}

impl GuestRuns {
    pub(crate) fn new(api: ChanApi) -> GuestRuns {
        GuestRuns {
            api,
            next: 1,
            runs: Vec::new(),
            ops: Vec::new(),
            ended: Vec::new(),
        }
    }

    /// Queues the open of `file` as root on pipes, no stdin; Err is why its OPEN cannot be made.
    pub(crate) fn try_run(
        &mut self,
        file: &str,
        args: Vec<String>,
        timeout: Duration,
        now: Instant,
    ) -> Result<RunId, String> {
        let root = User::Name("root".into());
        let opts = OpenOpts {
            size: PIPES_SIZE,
            term: None,
            env: &[],
            file: Some(file),
            args: &args,
            cwd: None,
            pipes: true,
            connect: None,
            user: Some(&root),
            detach: None,
            as_default: false,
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
        Ok(self.add(key, opened, result, now.checked_add(timeout)))
    }

    /// `try_run`; a run whose OPEN cannot be made ends at the next `turn` as `Failed`.
    pub(crate) fn run(
        &mut self,
        file: &str,
        args: Vec<String>,
        timeout: Duration,
        now: Instant,
    ) -> RunId {
        match self.try_run(file, args, timeout, now) {
            Ok(id) => id,
            Err(text) => {
                let (c, result) = oneshot();
                c.complete(Err(SessionError::new(SessionCode::Range, text)));
                let (_, opened) = oneshot();
                let key = self.api.next_key();
                self.add(key, opened, result, None)
            }
        }
    }

    fn add(
        &mut self,
        key: SessionKey,
        opened: Waiter<Result<Opening, SessionError>>,
        result: Waiter<ExecResult>,
        deadline: Option<Instant>,
    ) -> RunId {
        let id = RunId(self.next);
        self.next = self.next.saturating_add(1);
        self.runs.push(Run {
            id,
            key,
            opened,
            result,
            deadline,
        });
        id
    }

    /// Whether kwtty answered OPENED: for a live run, or one that ended in the last `turn`.
    pub(crate) fn opened(&self, id: RunId) -> bool {
        match self.runs.iter().find(|r| r.id == id) {
            Some(r) => r.opened(),
            None => self.ended.iter().any(|&(i, o)| i == id && o),
        }
    }

    /// The runs that ended or ran out, each once; a run that ran out is cancelled.
    pub(crate) fn turn(&mut self, now: Instant) -> Vec<(RunId, ExecOutcome)> {
        self.ended.clear();
        let mut out = Vec::new();
        let mut at = 0;
        while at < self.runs.len() {
            let Some((outcome, cancel)) = self.runs[at].check(now) else {
                at += 1;
                continue;
            };
            let r = self.runs.remove(at);
            if cancel {
                self.ops.push(Op::Cmd(r.key, Cmd::Cancel));
            }
            self.ended.push((r.id, r.opened()));
            out.push((r.id, outcome));
        }
        out
    }

    /// Stops waiting for `id` and cancels its program.
    pub(crate) fn cancel(&mut self, id: RunId) {
        if let Some(at) = self.runs.iter().position(|r| r.id == id) {
            let r = self.runs.remove(at);
            self.ops.push(Op::Cmd(r.key, Cmd::Cancel));
        }
    }

    /// The sessions to start and to cancel.
    pub(crate) fn take_ops(&mut self) -> Vec<Op> {
        std::mem::take(&mut self.ops)
    }

    pub(crate) fn next_deadline(&self) -> Option<Instant> {
        self.runs.iter().filter_map(|r| r.deadline).min()
    }

    /// The machine ended: nothing is waited for or started.
    pub(crate) fn shutdown(&mut self) {
        self.runs.clear();
        self.ops.clear();
    }
}
