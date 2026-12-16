// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The program around `run`: the flags, the terminal, the scripted input, the timeout, the
//! signals, and the exit line and code (`.agents/rust.md`). Only this file exits the process.

mod cli;

use std::io::{self, IsTerminal, Read, Write};
use std::panic::{self, AssertUnwindSafe};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::mpsc::{self, Receiver, Sender};
use std::sync::{Arc, Condvar, Mutex, Once, OnceLock, PoisonError};
use std::time::{Duration, Instant};
use std::{process, thread};

use cli::{Parsed, Step};
use wasmkernel::{Control, Exit, Snapshot, SnapshotOptions, SyncEnd, run};

/// How long a stop waits for the kernel to reach a stop point.
const GRACE: Duration = Duration::from_secs(2);
/// How long a `{suspend=FILE}` may take to write its file (js/cli.ts: 600 s).
const COMMIT_WAIT: Duration = Duration::from_secs(600);
/// How long `{sync}` waits for the block flush (js/cli.ts).
const SYNC_WAIT: Duration = Duration::from_secs(10);
/// Ctrl-] on a terminal quits with code 0.
const QUIT: u8 = 0x1d;
/// Only the signal thread takes these; every other thread blocks them.
const SIGNALS: [libc::c_int; 5] = [
    libc::SIGINT,
    libc::SIGTERM,
    libc::SIGHUP,
    libc::SIGQUIT,
    libc::SIGWINCH,
];

/// The terminal's modes before raw mode; every way out puts them back.
static SAVED: Mutex<Option<libc::termios>> = Mutex::new(None);
/// The machine's control, for the stops of the helper threads.
static CONTROL: OnceLock<Arc<Control>> = OnceLock::new();
/// The snapshots queued and not yet written; the exit waits for them to reach 0.
static PENDING: (Mutex<usize>, Condvar) = (Mutex::new(0), Condvar::new());
/// Set once `run` has returned: `main` owns the exit from then on.
static RUN_ENDED: AtomicBool = AtomicBool::new(false);

fn main() {
    let args: Result<Vec<String>, _> = std::env::args_os()
        .skip(1)
        .map(|a| a.into_string())
        .collect();
    let args = args.unwrap_or_else(|a| refuse(&format!("the argument {a:?} is not UTF-8")));
    let cli = match cli::parse_args(&args) {
        Parsed::Help => {
            let _ = Fd(1).write_all(cli::USAGE.as_bytes());
            process::exit(0)
        }
        Parsed::Refused(m) => refuse(&m),
        Parsed::Run(c) => c,
    };
    let steps = cli.input.as_deref().map(cli::parse_input_script);
    let steps = steps.transpose().unwrap_or_else(|m| refuse(&m));
    // As js/cli.ts: read before anything else starts.
    let restore = cli
        .restore
        .as_deref()
        .map(|p| load_snapshot(p, &cli.opts.cwd));

    // As js/cli.ts, before raw mode: a start that fails here leaves the terminal as it was.
    let mut opts = cli.opts;
    // The snapshot's count when none is given; one warning for the effective count.
    let cpus = match &restore {
        Some(s) if opts.cpus == 0 => s.cpus(),
        _ => opts.cpus,
    };
    if let Some(w) = cli::cpus_warning(
        cpus,
        std::thread::available_parallelism().map_or(1, |n| n.get()),
    ) {
        say(&w);
    }
    if let Some(s) = restore {
        if cli.distro_from_snapshot {
            opts.distro = cli::restore_distro(&s, |p| Path::new(p).exists());
        }
        let file = cli.restore.as_deref().unwrap_or(Path::new(""));
        say(&cli::restoring_line(&cli::rel_typed(file, &opts.cwd), &s));
        opts.restore = Some(s);
    }
    // Before the kernel is read, as js/cli.ts does it.
    match cli::open_mounts(&cli.mounts, &opts.cwd) {
        Ok(specs) => {
            if let Some(v) = opts.vsock.as_mut() {
                v.mounts = specs;
            }
        }
        Err(m) => fail(&m),
    }

    // Before any thread exists, so that every thread inherits the mask.
    let signals = block_signals();
    let control = Control::new();
    let _ = CONTROL.set(control.clone());
    let hook = panic::take_hook();
    panic::set_hook(Box::new(move |info| {
        restore_terminal();
        hook(info);
    }));
    let _restore = Restore;

    let stdout_tty = io::stdout().is_terminal();
    let follow_size = cli.size.is_none() && stdout_tty;
    if let Some((cols, rows)) = cli.size.or_else(|| follow_size.then(window_size).flatten()) {
        control.set_size(cols, rows);
    }
    let stdin_tty = io::stdin().is_terminal();
    let interactive = stdin_tty && steps.is_none();
    if interactive && let Err(e) = raw_mode() {
        say(&format!("[host] cannot put the terminal in raw mode: {e}"));
    }

    let c = control.clone();
    spawn("signals", move || on_signals(signals, &c, follow_size));
    let c = control.clone();
    if let Some(steps) = steps {
        let delay = cli.input_delay;
        spawn("input", move || play(&c, delay, steps));
    } else if interactive || !stdin_tty {
        spawn("stdin", move || feed(&c, interactive));
    }
    if let Some(t) = cli.timeout {
        let c = control.clone();
        // As in js/cli.ts, the clock starts once the kernel is compiled and instantiated.
        spawn("timeout", move || {
            if !c.wait_started() {
                return;
            }
            thread::sleep(secs(t));
            stop(Exit {
                code: 124,
                reason: format!("timeout after {t}s"),
            });
        });
    }

    let exit = panic::catch_unwind(AssertUnwindSafe(|| {
        // Each log line in one write.
        let log = io::LineWriter::new(Fd(2));
        run(&opts, control, Box::new(Stdout), Box::new(log))
    }));
    let exit = exit.unwrap_or_else(|_| Exit {
        code: 255,
        reason: "host error: a panic".into(),
    });
    after_run();
    finish(&exit)
}

/// `run` has returned: `main` owns the exit from now on, once the queued snapshots are written.
fn after_run() {
    RUN_ENDED.store(true, Ordering::SeqCst);
    wait_for_snapshots();
}

/// js/cli.ts's `--restore FILE` read: `[host] cannot load the snapshot REL: MSG`, exit 1.
fn load_snapshot(path: &Path, cwd: &Path) -> Arc<Snapshot> {
    // Opened first, so that a missing file keeps the io error's own text.
    let opened = std::fs::File::open(path).map_err(|e| e.to_string());
    let snap = opened.and_then(|_| Snapshot::read_file(path).map_err(|e| e.to_string()));
    match snap {
        Ok(s) => Arc::new(s),
        Err(m) => fail(&format!(
            "cannot load the snapshot {}: {m}",
            cli::rel_typed(path, cwd)
        )),
    }
}

/// A refused command line: one line and code 255, before anything has started.
fn refuse(m: &str) -> ! {
    say(&format!("[host] {m}"));
    process::exit(255)
}

/// A start the host could not make as asked: one line and code 1, before the kernel is read.
fn fail(m: &str) -> ! {
    say(&format!("[host] {m}"));
    process::exit(1)
}

/// One line on stderr, in one write.
fn say(line: &str) {
    let _ = Fd(2).write_all(format!("{line}\n").as_bytes());
}

/// The one way out after a boot: the terminal back, the exit line, the code.
fn finish(e: &Exit) -> ! {
    static END: Mutex<()> = Mutex::new(());
    // A second caller waits here until the first has ended the process.
    let _end = END.lock().unwrap_or_else(PoisonError::into_inner);
    restore_terminal();
    say(&format!("[host] kernel exited: {e}"));
    process::exit(e.code)
}

/// A stop of the CLI: the kernel ends at its next stop point, or the process after GRACE.
fn stop(exit: Exit) {
    let Some(control) = CONTROL.get() else {
        return;
    };
    control.stop(exit);
    static TIMER: Once = Once::new();
    TIMER.call_once(|| {
        let control = control.clone();
        spawn("grace", move || {
            thread::sleep(GRACE);
            if let Some(e) = grace_exit(&control, RUN_ENDED.load(Ordering::SeqCst)) {
                finish(&e);
            }
        });
    });
}

/// What the grace thread ends the process with: the first stop (it wins, as in the machine).
fn grace_exit(control: &Control, run_ended: bool) -> Option<Exit> {
    // Once `run` has returned, the kernel did reach its end and `main` owns the exit.
    control.stop_requested().filter(|_| !run_ended)
}

/// A helper thread; its panic stops the machine with a host error.
fn spawn(name: &str, f: impl FnOnce() + Send + 'static) {
    let what = format!("the {name} thread");
    let body = {
        let what = what.clone();
        move || {
            if panic::catch_unwind(AssertUnwindSafe(f)).is_err() {
                stop(Exit {
                    code: 255,
                    reason: format!("host error: a panic in {what}"),
                });
            }
        }
    };
    if let Err(e) = thread::Builder::new().name(name.into()).spawn(body) {
        finish(&Exit {
            code: 255,
            reason: format!("host error: cannot start {what}: {e}"),
        });
    }
}

fn secs(s: f64) -> Duration {
    Duration::try_from_secs_f64(s).unwrap_or(Duration::MAX)
}

/// Types the `--input` script into the console, `delay` after the kernel's start.
fn play(control: &Arc<Control>, delay: f64, steps: Vec<Step>) {
    if !control.wait_started() {
        return;
    }
    thread::sleep(secs(delay));
    let mut queue = None;
    for s in steps {
        match s {
            Step::Send(b) => control.push_input(&b),
            Step::Wait(t) => thread::sleep(secs(t)),
            Step::Sync => sync(control),
            Step::Save(f) => enqueue(control, &mut queue, f, false),
            Step::Suspend(f) => enqueue(control, &mut queue, f, true),
        }
    }
}

/// `{save=FILE}` and `{suspend=FILE}`: queued for the one `snapshot` thread, so the script goes on.
fn enqueue(
    control: &Arc<Control>,
    queue: &mut Option<Sender<(PathBuf, bool)>>,
    file: PathBuf,
    stop: bool,
) {
    let tx = queue.get_or_insert_with(|| {
        let (tx, rx) = mpsc::channel();
        let control = control.clone();
        spawn("snapshot", move || take_snapshots(&control, rx));
        tx
    });
    *PENDING.0.lock().unwrap_or_else(PoisonError::into_inner) += 1;
    let _ = tx.send((file, stop));
}

/// Takes the queued snapshots one after another, each written before the next starts.
fn take_snapshots(control: &Control, rx: Receiver<(PathBuf, bool)>) {
    /// However the thread ends, nothing is left to wait for.
    struct Done;
    impl Drop for Done {
        fn drop(&mut self) {
            *PENDING.0.lock().unwrap_or_else(PoisonError::into_inner) = 0;
            PENDING.1.notify_all();
        }
    }
    let _done = Done;
    for (file, stop) in rx {
        write_snapshot(control, &file, stop);
        let mut n = PENDING.0.lock().unwrap_or_else(PoisonError::into_inner);
        *n = n.saturating_sub(1);
        PENDING.1.notify_all();
    }
}

/// One snapshot and its file, with js/cli.ts's line. A `{suspend=}` commits: the kernel stops
/// only once the file is in place, and runs on when it cannot be written.
fn write_snapshot(control: &Control, file: &Path, stop: bool) {
    let t = Instant::now();
    let taken = if stop {
        let file = file.to_path_buf();
        control
            .snapshot(SnapshotOptions {
                commit: Some(Box::new(move |snap, token| {
                    let given_up = || token.is_cancelled();
                    persist(&snap, &file, t, given_up).map_err(|e| e.to_string())
                })),
                commit_timeout: COMMIT_WAIT,
                ..SnapshotOptions::default()
            })
            .map(drop)
            .map_err(|e| e.to_string())
    } else {
        let taken = control.snapshot(SnapshotOptions::default());
        let taken = taken.map_err(|e| e.to_string());
        taken.and_then(|s| persist(&s, file, t, || false).map_err(|e| e.to_string()))
    };
    if let Err(e) = taken {
        say(&format!("\n[host] snapshot failed: {e}"));
    }
}

/// Writes `snap` to `file`, unless given up first, and says so; `t` is when the snapshot was
/// asked for.
fn persist(
    snap: &Snapshot,
    file: &Path,
    t: Instant,
    given_up: impl Fn() -> bool,
) -> io::Result<()> {
    let copied = t.elapsed();
    let w = Instant::now();
    let n = snap.write_file_unless(file, given_up)?;
    say(&cli::snapshot_line(file, n, snap, copied, w.elapsed()));
    Ok(())
}

/// Waits until every queued snapshot is written (or given up).
fn wait_for_snapshots() {
    let mut n = PENDING.0.lock().unwrap_or_else(PoisonError::into_inner);
    while *n > 0 {
        n = PENDING.1.wait(n).unwrap_or_else(PoisonError::into_inner);
    }
}

/// `{sync}`: logs the request, and on its own thread the time to the flush; the script goes on.
fn sync(control: &Arc<Control>) {
    say("\n[host] sync requested");
    let control = control.clone();
    spawn("sync", move || match control.sync(SYNC_WAIT) {
        Ok(d) => say(&format!(
            "[host] sync: block flush after {:.0} ms",
            d.as_secs_f64() * 1e3
        )),
        Err(SyncEnd::Timeout) => say("[host] sync: no block flush within 10 s"),
        Err(SyncEnd::Stopped) => {}
    });
}

/// Feeds stdin to the console; on a terminal Ctrl-] quits. The end of a pipe is no event (js/cli.ts).
fn feed(control: &Control, terminal: bool) {
    let mut buf = [0; 4096];
    loop {
        let n = match io::stdin().read(&mut buf) {
            Ok(0) => return,
            Ok(n) => n,
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            Err(e) if e.kind() == io::ErrorKind::WouldBlock => {
                wait_for(0, libc::POLLIN);
                continue;
            }
            Err(_) => return,
        };
        if terminal && buf[..n].contains(&QUIT) {
            let _ = Fd(2).write_all(b"\n[host] Ctrl-] pressed, exiting\n");
            stop(Exit {
                code: 0,
                reason: "user quit".into(),
            });
            return;
        }
        control.push_input(&buf[..n]);
    }
}

/// Never runs, since the signals stay blocked; see `block_signals`.
extern "C" fn pending(_: libc::c_int) {}

fn block_signals() -> libc::sigset_t {
    // SAFETY: sigset_t is plain data, and sigemptyset initializes it before use.
    let mut set: libc::sigset_t = unsafe { std::mem::zeroed() };
    // SAFETY: set is a valid sigset_t, the signal numbers are valid, the old mask is not wanted.
    unsafe {
        libc::sigemptyset(&mut set);
        for s in SIGNALS {
            libc::sigaddset(&mut set, s);
        }
        libc::pthread_sigmask(libc::SIG_BLOCK, &set, std::ptr::null_mut());
    }
    // macOS drops a blocked signal that is ignored (SIGWINCH, or one that came ignored);
    // a handler keeps it pending for sigwait.
    // SAFETY: sigaction is plain data; the handler does nothing, so it is async-signal-safe.
    unsafe {
        let mut a: libc::sigaction = std::mem::zeroed();
        a.sa_sigaction = pending as extern "C" fn(libc::c_int) as libc::sighandler_t;
        for s in SIGNALS {
            libc::sigaction(s, &a, std::ptr::null_mut());
        }
    }
    set
}

/// SIGWINCH reads the window size again; the others stop with 128 + the signal number.
fn on_signals(set: libc::sigset_t, control: &Control, follow_size: bool) {
    loop {
        let mut sig = 0;
        // SAFETY: set is a valid signal set and sig a valid place for the number.
        if unsafe { libc::sigwait(&set, &mut sig) } != 0 {
            return;
        }
        let name = match sig {
            libc::SIGWINCH => {
                if follow_size && let Some((cols, rows)) = window_size() {
                    control.set_size(cols, rows);
                }
                continue;
            }
            libc::SIGINT => "SIGINT",
            libc::SIGTERM => "SIGTERM",
            libc::SIGQUIT => "SIGQUIT",
            _ => "SIGHUP",
        };
        stop(Exit {
            code: 128 + sig,
            reason: format!("signal {name}"),
        });
    }
}

/// The size of the terminal on stdout, as (cols, rows).
fn window_size() -> Option<(u16, u16)> {
    // SAFETY: winsize is plain data.
    let mut w: libc::winsize = unsafe { std::mem::zeroed() };
    // SAFETY: TIOCGWINSZ fills one winsize.
    let ok = unsafe { libc::ioctl(1, libc::TIOCGWINSZ, &mut w) } == 0;
    ok.then_some((w.ws_col, w.ws_row))
}

/// Raw mode as Node's setRawMode (libuv): no echo, no line editing, no signal keys; ONLCR stays.
fn raw_mode() -> io::Result<()> {
    // SAFETY: termios is plain data; tcgetattr fills it.
    let mut t: libc::termios = unsafe { std::mem::zeroed() };
    // SAFETY: fd 0 and a valid termios to fill.
    if unsafe { libc::tcgetattr(0, &mut t) } != 0 {
        return Err(io::Error::last_os_error());
    }
    let mut raw = t;
    raw.c_iflag &= !(libc::BRKINT | libc::ICRNL | libc::INPCK | libc::ISTRIP | libc::IXON);
    raw.c_oflag |= libc::ONLCR;
    raw.c_cflag |= libc::CS8;
    raw.c_lflag &= !(libc::ECHO | libc::ICANON | libc::IEXTEN | libc::ISIG);
    raw.c_cc[libc::VMIN] = 1;
    raw.c_cc[libc::VTIME] = 0;
    *SAVED.lock().unwrap_or_else(PoisonError::into_inner) = Some(t);
    // SAFETY: fd 0 and a valid termios.
    if unsafe { libc::tcsetattr(0, libc::TCSADRAIN, &raw) } != 0 {
        return Err(io::Error::last_os_error());
    }
    Ok(())
}

fn restore_terminal() {
    let saved = SAVED.lock().unwrap_or_else(PoisonError::into_inner).take();
    if let Some(t) = saved {
        // SAFETY: fd 0 and the termios that tcgetattr filled.
        unsafe { libc::tcsetattr(0, libc::TCSANOW, &t) };
    }
}

/// Puts the terminal back when `main` unwinds.
struct Restore;

impl Drop for Restore {
    fn drop(&mut self) {
        restore_terminal();
    }
}

fn wait_for(fd: libc::c_int, events: libc::c_short) {
    let mut p = libc::pollfd {
        fd,
        events,
        revents: 0,
    };
    // SAFETY: one valid pollfd.
    if unsafe { libc::poll(&mut p, 1, -1) } < 0 {
        thread::sleep(Duration::from_millis(10));
    }
}

/// An fd written with write(2). EAGAIN on a non-blocking fd (shared with the parent) waits for room.
struct Fd(libc::c_int);

impl Write for Fd {
    fn write(&mut self, b: &[u8]) -> io::Result<usize> {
        loop {
            // SAFETY: b is valid for b.len() bytes.
            let n = unsafe { libc::write(self.0, b.as_ptr().cast(), b.len()) };
            if n >= 0 {
                return Ok(n as usize);
            }
            let e = io::Error::last_os_error();
            match e.kind() {
                io::ErrorKind::Interrupted => {}
                io::ErrorKind::WouldBlock => wait_for(self.0, libc::POLLOUT),
                _ => return Err(e),
            }
        }
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

/// The console on fd 1; a write that fails stops the machine with "output closed".
struct Stdout;

impl Write for Stdout {
    fn write(&mut self, b: &[u8]) -> io::Result<usize> {
        Fd(1).write(b).inspect_err(|_| {
            stop(Exit {
                code: 255,
                reason: "output closed".into(),
            })
        })
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_grace_exit_leaves_the_exit_to_main_once_run_has_returned() {
        let control = Control::new();
        control.stop(Exit {
            code: 124,
            reason: "timeout".into(),
        });
        let grace = || grace_exit(&control, RUN_ENDED.load(Ordering::SeqCst)).map(|e| e.code);
        assert_eq!(grace(), Some(124));
        after_run();
        assert_eq!(grace(), None);
    }
}
