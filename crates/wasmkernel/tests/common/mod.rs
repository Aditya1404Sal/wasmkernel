// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! What the guest panic and task cap tests share: machines on `UNKERNEL_TEST_SMP_KERNEL` with the
//! base shell beside it, one compile cache, and this process's thread count around each machine.

use std::fs;
use std::io::{self, Write};
use std::path::PathBuf;
use std::sync::atomic::{AtomicU32, Ordering};
use std::sync::{Arc, Mutex, PoisonError, mpsc};
use std::thread;
use std::time::{Duration, Instant};

use wasmkernel::{
    Command, Control, End, Exit, Initrd, Machine, Options, SessionCode, User, process_thread_count,
};

/// The log of one machine.
#[derive(Clone, Default)]
pub struct Sink(Arc<Mutex<Vec<u8>>>);

impl Sink {
    pub fn text(&self) -> String {
        let bytes = self.0.lock().unwrap_or_else(PoisonError::into_inner);
        String::from_utf8_lossy(&bytes).into_owned()
    }
}

impl Write for Sink {
    fn write(&mut self, b: &[u8]) -> io::Result<usize> {
        let mut bytes = self.0.lock().unwrap_or_else(PoisonError::into_inner);
        bytes.extend_from_slice(b);
        Ok(b.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

/// This process's threads.
fn threads() -> u32 {
    process_thread_count().expect("this process's thread count")
}

/// This process's threads once the count has held for 500 ms (5 s at most): an ended machine's
/// detached threads end just after its exit.
pub fn settled_threads() -> u32 {
    let end = Instant::now() + Duration::from_secs(5);
    let (mut n, mut since) = (threads(), Instant::now());
    while since.elapsed() < Duration::from_millis(500) && Instant::now() < end {
        thread::sleep(Duration::from_millis(10));
        let now = threads();
        if now != n {
            (n, since) = (now, Instant::now());
        }
    }
    n
}

/// The SMP kernel, its base shell, and a compile cache that lives as long as this.
pub struct Set {
    kernel: PathBuf,
    base: PathBuf,
    cache: PathBuf,
}

impl Set {
    /// None, after the skip line, without the variable or without `initramfs/base.cpio` beside it.
    pub fn from_env() -> Option<Set> {
        let Some(kernel) = std::env::var_os("UNKERNEL_TEST_SMP_KERNEL").map(PathBuf::from) else {
            eprintln!("skipped: set UNKERNEL_TEST_SMP_KERNEL");
            return None;
        };
        let base = kernel.with_file_name("initramfs").join("base.cpio");
        if !base.is_file() {
            eprintln!("skipped: no initramfs/base.cpio beside UNKERNEL_TEST_SMP_KERNEL");
            return None;
        }
        // A new folder for each Set: the tests of one binary run at once.
        static NEXT: AtomicU32 = AtomicU32::new(0);
        let cache = loop {
            let n = NEXT.fetch_add(1, Ordering::Relaxed);
            let dir = format!("unk-panic-{}-{n}", std::process::id());
            let dir = std::env::temp_dir().join(dir);
            match fs::create_dir(&dir) {
                Ok(()) => break dir,
                Err(e) if e.kind() == io::ErrorKind::AlreadyExists => {}
                Err(e) => panic!("{}: {e}", dir.display()),
            }
        };
        Some(Set {
            kernel,
            base,
            cache,
        })
    }

    /// A machine on `cpus` CPUs with the base shell, its options changed by `tweak`, and its log.
    pub fn start(&self, cpus: u32, tweak: impl FnOnce(&mut Options)) -> (Machine, Sink) {
        let mut opts = Options {
            kernel: Some(self.kernel.clone()),
            initrd: Initrd::File(self.base.clone()),
            cache_dir: Some(self.cache.clone()),
            cpus,
            ..Options::default()
        };
        tweak(&mut opts);
        let log = Sink::default();
        let (out, g) = (Box::new(io::sink()), Box::new(log.clone()));
        let m = Machine::start(opts, Control::new(), out, g)
            .unwrap_or_else(|e| panic!("the machine starts: {e:?} {}", log.text()));
        (m, log)
    }

    /// A machine that runs a command and is stopped, so that what wasmtime keeps for the whole
    /// process (its compile threads, macOS's exception port thread) is there before a count.
    pub fn warm_up(&self, cpus: u32) {
        let (m, log) = self.start(cpus, |_| {});
        let root = User::Name("root".into());
        let done = m.exec(&Command::new("/bin/sh").args(["-c", "true"]).user(root));
        assert!(done.is_ok(), "{done:?} {}", log.text());
        let exit = Exit {
            code: 0,
            reason: "warmed up".into(),
        };
        assert_eq!(m.stop(exit).code, 0, "{}", log.text());
    }

    /// A machine on `cpus` CPUs whose guest panics (`echo c > /proc/sysrq-trigger` as root):
    /// exit 253, told before the command's session ends with the machine, no `did not stop` line,
    /// and within 3 s this process back at `baseline` threads. The time from the spawn to the
    /// exit. `what` names the round in the messages.
    pub fn panic_round(&self, what: &str, cpus: u32, baseline: u32) -> Duration {
        let (m, log) = self.start(cpus, |_| {});
        let root = User::Name("root".into());
        let sysrq = Command::new("/bin/sh")
            .args(["-c", "echo c > /proc/sysrq-trigger"])
            .user(root);
        let began = Instant::now();
        // The session ends only with the machine, which it ends: waited for on a thread that
        // holds no `Machine`, so the drop below stops a machine that never ended.
        let (tx, rx) = mpsc::channel();
        let waiter = match m.spawn(&sysrq) {
            Ok(mut p) => thread::spawn(move || drop(tx.send(p.wait()))),
            Err(e) => thread::spawn(move || drop(tx.send(Err(e)))),
        };
        let end = rx.recv_timeout(Duration::from_secs(10));
        let told = m.wait_timeout(Duration::ZERO);
        let exit = m.wait_timeout(Duration::from_secs(10));
        let took = began.elapsed();
        drop(m);
        let deadline = Instant::now() + Duration::from_secs(3);
        while !waiter.is_finished() && Instant::now() < deadline {
            thread::sleep(Duration::from_millis(10));
        }
        let text = log.text();
        assert!(
            waiter.is_finished(),
            "{what}: the session did not end: {text}"
        );
        waiter.join().unwrap();
        // Lost once open, or ECONNABORTED when the panic came before kwtty's answer.
        let ended = match &end {
            Ok(Ok(End::Lost)) => true,
            Ok(Err(e)) => e.code == SessionCode::Econnaborted,
            _ => false,
        };
        assert!(ended, "{what}: the session's end: {end:?}: {text}");
        assert!(
            told.is_some(),
            "{what}: the session ended before the exit was told: {text}"
        );
        assert_eq!(exit.map(|e| e.code), Some(253), "{what}: {text}");
        while threads() != baseline && Instant::now() < deadline {
            thread::sleep(Duration::from_millis(10));
        }
        let (now, text) = (threads(), log.text());
        assert!(
            !text.contains("did not stop"),
            "{what}: a thread was left running; the log:\n{text}"
        );
        assert_eq!(
            now, baseline,
            "{what}: threads after the end; the log:\n{text}"
        );
        took
    }
}

impl Drop for Set {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.cache);
    }
}
