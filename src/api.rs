// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The embedding API: the handle of a machine that runs on a thread of its own.

use std::io::Write;
use std::sync::Arc;
use std::thread;
use std::time::Duration;

use crate::chanloop::ChanApi;
use crate::console::{Control, Exit};
use crate::machine::{Options, run_machine};
use crate::release::Lookup;
use crate::stream::{Lost, Waiter, oneshot};

/// The stack of the thread `cpu`: what the CLI's main thread gives `run`.
const CPU_STACK: usize = 8 << 20;

/// One running machine; any thread can wait on it or stop it. Dropping the last clone stops it:
/// an embedder that wants the machine to run on keeps a clone.
#[derive(Clone)]
pub struct Machine(Arc<Inner>);

/// What the clones share. No part of the machine holds it, so the last clone's drop comes.
struct Inner {
    control: Arc<Control>,
    #[allow(dead_code)] // used by exec and spawn (Task 9)
    chan: Option<ChanApi>,
    exit: Waiter<Exit>,
}

impl Drop for Inner {
    /// Stops the machine without waiting for its end; a machine that has ended keeps its exit.
    fn drop(&mut self) {
        self.control.stop(Exit {
            code: 1,
            reason: "the last machine handle was dropped".into(),
        });
    }
}

impl Machine {
    /// Returns once the kernel is loaded, compiled and instantiated; Err is the exit `run` would have returned.
    pub fn start(
        opts: Options,
        control: Arc<Control>,
        out: Box<dyn Write + Send>,
        log: Box<dyn Write + Send>,
    ) -> Result<Machine, Exit> {
        let lookup = Lookup {
            cwd: opts.cwd.clone(),
            ..Lookup::from_env()
        };
        Machine::start_in(opts, lookup, control, out, log)
    }

    /// `start` with the release lookup `l`, whose `cwd` is `opts.cwd`.
    pub(crate) fn start_in(
        opts: Options,
        l: Lookup,
        control: Arc<Control>,
        out: Box<dyn Write + Send>,
        log: Box<dyn Write + Send>,
    ) -> Result<Machine, Exit> {
        let (done, exit) = oneshot();
        let (booted, boot) = oneshot();
        let c = control.clone();
        let spawned = thread::Builder::new()
            .name("cpu".into())
            .stack_size(CPU_STACK)
            .spawn(move || {
                let on_boot = |b: Result<_, &Exit>| booted.complete(b.map_err(Exit::clone));
                done.complete(run_machine(&opts, &l, c, out, log, on_boot));
            });
        if let Err(e) = spawned {
            let exit = Exit {
                code: 1,
                reason: format!("cannot start the machine's thread: {e}"),
            };
            control.stop(exit.clone());
            return Err(exit);
        }
        match boot.wait(None) {
            Some(Ok(Ok(chan))) => Ok(Machine(Arc::new(Inner {
                control,
                chan,
                exit,
            }))),
            Some(Ok(Err(e))) => Err(e),
            // The thread ended before its boot was told.
            _ => Err(exit_of(&exit)),
        }
    }

    /// The machine's exit, once it has ended; any number of times, from any clone.
    pub fn wait(&self) -> Exit {
        exit_of(&self.0.exit)
    }

    /// `wait` for at most `d`: None while the machine runs.
    pub fn wait_timeout(&self, d: Duration) -> Option<Exit> {
        self.0.exit.wait(Some(d)).map(ended)
    }

    /// Stops the machine with `exit` unless it has ended or another stop came first; its exit.
    pub fn stop(&self, exit: Exit) -> Exit {
        self.0.control.stop(exit);
        self.wait()
    }

    #[cfg(test)]
    pub(crate) fn chan(&self) -> Option<&ChanApi> {
        self.0.chan.as_ref()
    }

    #[cfg(test)]
    pub(crate) fn for_test(
        control: Arc<Control>,
        chan: Option<ChanApi>,
        exit: Waiter<Exit>,
    ) -> Machine {
        Machine(Arc::new(Inner {
            control,
            chan,
            exit,
        }))
    }
}

/// Waits for the machine's exit.
fn exit_of(w: &Waiter<Exit>) -> Exit {
    // Without a limit the wait ends with a result.
    ended(w.wait(None).unwrap_or(Err(Lost)))
}

/// The machine's exit; a thread that ended without one gives code 1.
fn ended(r: Result<Exit, Lost>) -> Exit {
    r.unwrap_or_else(|Lost| Exit {
        code: 1,
        reason: "the machine's thread ended without an exit".into(),
    })
}

#[cfg(test)]
mod tests {
    use std::io;
    use std::time::Instant;

    use super::*;
    use crate::machine::tests::{
        Sink, idle_kernel, kernel_options, lookup, options, run, tiny, wat, yielding_kernel,
    };
    use crate::testdir::TempDir;
    use crate::vsock::Vsock;

    /// `Machine::start_in` on `opts` with the tests' lookup; `out` and `log` both go to the sink.
    fn start(opts: &Options) -> (Result<Machine, Exit>, Arc<Control>, Sink) {
        let (control, sink) = (Control::new(), Sink::default());
        let (out, log) = (Box::new(sink.clone()), Box::new(sink.clone()));
        let m = Machine::start_in(opts.clone(), lookup(opts), control.clone(), out, log);
        (m, control, sink)
    }

    fn test_stop() -> Exit {
        Exit {
            code: 124,
            reason: "test".into(),
        }
    }

    #[test]
    fn start_returns_once_the_kernel_runs_and_wait_gives_its_exit() {
        let dir = TempDir::new();
        let k = wat(&tiny("", "(call $exit (i32.const 7))"));
        let (m, _, _) = start(&kernel_options(&dir, &k));
        let m = m.expect("the machine starts");
        assert!(m.chan().is_none(), "no channel without the device");
        let other = m.clone();
        for e in [m.wait(), m.wait(), other.wait()] {
            assert_eq!((e.code, e.reason.as_str()), (7, "halt"));
        }
        let e = m.wait_timeout(Duration::from_millis(1));
        assert_eq!(e.map(|e| e.code), Some(7));
    }

    #[test]
    fn a_start_error_is_the_exit_run_would_give() {
        let dir = TempDir::new();
        let opts = options(dir.0.join("no-such.wasm"), &dir.cache());
        let (m, control, _) = start(&opts);
        let ran = run(
            &opts,
            Control::new(),
            Box::new(io::sink()),
            Box::new(io::sink()),
        );
        assert_eq!(ran.code, 1, "{ran:?}");
        assert_eq!(m.err().as_ref(), Some(&ran));
        // As after run: the machine is over before start returns.
        assert_eq!(control.stop_requested(), Some(ran));
    }

    #[test]
    fn wait_timeout_is_none_while_the_machine_runs_and_stop_ends_it() {
        let dir = TempDir::new();
        let (m, _, _) = start(&kernel_options(&dir, &idle_kernel()));
        let m = m.expect("the machine starts");
        assert_eq!(m.wait_timeout(Duration::from_millis(100)), None);
        let t = Instant::now();
        let e = m.stop(test_stop());
        assert!(t.elapsed() < Duration::from_secs(2), "{:?}", t.elapsed());
        assert_eq!(e, test_stop());
        assert_eq!(m.wait(), e);
    }

    #[test]
    fn start_returns_before_the_kernel_exits() {
        let dir = TempDir::new();
        let (m, control, _) = start(&kernel_options(&dir, &yielding_kernel()));
        let m = m.expect("the machine starts");
        assert_eq!(m.wait_timeout(Duration::ZERO), None);
        assert!(control.wait_started());
        assert_eq!(m.stop(test_stop()), test_stop());
    }

    #[test]
    fn the_channel_ends_with_the_machine() {
        let dir = TempDir::new();
        let mut opts = kernel_options(&dir, &wat(&tiny("", "(call $exit (i32.const 0))")));
        opts.vsock = Some(Vsock::closed());
        let (m, _, _) = start(&opts);
        let m = m.expect("the machine starts");
        assert_eq!(m.wait().code, 0);
        assert!(m.chan().expect("the device's channel").is_down());
    }

    #[test]
    fn a_thread_that_ended_without_an_exit_gives_code_1() {
        let (done, exit) = oneshot::<Exit>();
        drop(done);
        let m = Machine::for_test(Control::new(), None, exit);
        let want = Exit {
            code: 1,
            reason: "the machine's thread ended without an exit".into(),
        };
        assert_eq!(m.wait(), want);
        assert_eq!(m.wait_timeout(Duration::ZERO), Some(want));
    }

    #[test]
    fn machine_is_send_sync_and_clone() {
        fn check<T: Send + Sync + Clone>() {}
        check::<Machine>();
    }

    #[test]
    fn dropping_the_last_machine_stops_it() {
        let dir = TempDir::new();
        let mut opts = kernel_options(&dir, &idle_kernel());
        opts.vsock = Some(Vsock::closed());

        // A clone kept elsewhere keeps the machine running.
        let (m, control, _) = start(&opts);
        let kept = m.expect("the machine starts").clone();
        assert_eq!(kept.wait_timeout(Duration::from_millis(100)), None);
        assert_eq!(control.stop_requested(), None);
        assert_eq!(kept.stop(test_stop()), test_stop());

        let (m, control, sink) = start(&opts);
        let m = m.expect("the machine starts");
        let chan = m.chan().expect("the device's channel").clone();
        let t = Instant::now();
        drop(m);
        // The CPU thread drops `out` and `log` at its end; the channel thread shuts its API.
        let over = || Arc::strong_count(&sink.buf) == 1 && chan.is_down();
        while !over() && t.elapsed() < Duration::from_secs(2) {
            thread::sleep(Duration::from_millis(10));
        }
        assert!(
            over(),
            "the machine still runs 2 s after its last handle was dropped"
        );
        let dropped = Exit {
            code: 1,
            reason: "the last machine handle was dropped".into(),
        };
        assert_eq!(control.stop_requested(), Some(dropped));
        // Not even "[host] vsock: the channel thread did not stop within 2 s; left running".
        assert_eq!(sink.text(), "");
    }
}
