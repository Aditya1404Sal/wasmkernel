// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Lifetimes: a temporary sandbox goes after its idle time or at its plan's age, and a profile
//! with nothing in it closes. `Ticks` sweeps every 30 s and samples usage every minute.

use std::panic::{self, AssertUnwindSafe};
use std::sync::{Arc, Condvar, Mutex};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

use crate::machines::Machines;
use crate::service::Service;
use crate::usage;

pub const SWEEP_EVERY: Duration = Duration::from_secs(30);
pub const SAMPLE_EVERY: Duration = Duration::from_secs(60);
/// A profile with no live sandbox and no call for this long shuts down.
pub const PROFILE_IDLE: Duration = Duration::from_secs(600);

/// The first SIGINT or SIGTERM; without a SIGTERM handler (logged), SIGINT only.
pub async fn stop_signal() {
    let interrupted = async {
        if tokio::signal::ctrl_c().await.is_err() {
            std::future::pending::<()>().await;
        }
    };
    match tokio::signal::unix::signal(tokio::signal::unix::SignalKind::terminate()) {
        Ok(mut terminated) => tokio::select! {
            () = interrupted => {}
            _ = terminated.recv() => {}
        },
        Err(e) => {
            eprintln!("wasmkernel-server: no SIGTERM handler ({e}): only SIGINT stops it");
            interrupted.await;
        }
    }
}

/// Deletes each temporary sandbox idle longer than its idle time or older than its plan's age
/// (its machine, live and saved disks, and entry) that no call holds, then shuts the idle
/// profiles down.
pub fn sweep(svc: &Service) {
    svc.expire();
    svc.close_idle(PROFILE_IDLE);
}

/// The threads that sweep and sample until `stop`.
pub struct Ticks {
    stopped: Arc<(Mutex<bool>, Condvar)>,
    threads: Vec<JoinHandle<()>>,
}

impl Ticks {
    pub fn start(svc: Arc<Service>) -> std::io::Result<Ticks> {
        let mut ticks = Ticks::none();
        let sweeping = svc.clone();
        ticks.every("sweep", SWEEP_EVERY, move || sweep(&sweeping))?;
        ticks.every("usage", SAMPLE_EVERY, move || usage::sample(&svc))?;
        Ok(ticks)
    }

    /// The ticks of a `sandboxes` process: its idle profiles shut down.
    pub fn closing_idle(machines: Arc<dyn Machines>) -> std::io::Result<Ticks> {
        let mut ticks = Ticks::none();
        ticks.every("sweep", SWEEP_EVERY, move || {
            machines.close_idle(PROFILE_IDLE)
        })?;
        Ok(ticks)
    }

    fn none() -> Ticks {
        Ticks {
            stopped: Arc::new((Mutex::new(false), Condvar::new())),
            threads: Vec::new(),
        }
    }

    /// Runs `f` every `period` on a thread of its own; a panic in it is logged.
    fn every(
        &mut self,
        what: &'static str,
        period: Duration,
        f: impl Fn() + Send + 'static,
    ) -> std::io::Result<()> {
        let stopped = self.stopped.clone();
        let thread = thread::Builder::new()
            .name(format!("wks-{what}"))
            .spawn(move || {
                let (flag, changed) = &*stopped;
                loop {
                    let next = Instant::now() + period;
                    let mut stop = flag.lock().unwrap_or_else(|e| e.into_inner());
                    while !*stop {
                        let left = next.saturating_duration_since(Instant::now());
                        if left.is_zero() {
                            break;
                        }
                        stop = changed
                            .wait_timeout(stop, left)
                            .unwrap_or_else(|e| e.into_inner())
                            .0;
                    }
                    if *stop {
                        return;
                    }
                    drop(stop);
                    if panic::catch_unwind(AssertUnwindSafe(&f)).is_err() {
                        eprintln!("wasmkernel-server: a {what} tick panicked");
                    }
                }
            })?;
        self.threads.push(thread);
        Ok(())
    }

    /// Stops the threads; a sweep or sample under way ends first.
    pub fn stop(mut self) {
        self.signal();
        for thread in std::mem::take(&mut self.threads) {
            let _ = thread.join();
        }
    }

    fn signal(&self) {
        let (flag, changed) = &*self.stopped;
        *flag.lock().unwrap_or_else(|e| e.into_inner()) = true;
        changed.notify_all();
    }
}

impl Drop for Ticks {
    fn drop(&mut self) {
        self.signal();
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering};

    #[test]
    fn a_tick_runs_every_period_until_stop() {
        let count = Arc::new(AtomicUsize::new(0));
        let mut ticks = Ticks::none();
        let counted = count.clone();
        ticks
            .every("test", Duration::from_millis(10), move || {
                counted.fetch_add(1, Ordering::SeqCst);
            })
            .unwrap();
        ticks
            .every("panics", Duration::from_millis(10), || panic!("a tick"))
            .unwrap();
        thread::sleep(Duration::from_millis(200));
        let begun = Instant::now();
        ticks.stop();
        // A stop does not wait out the period.
        assert!(begun.elapsed() < Duration::from_secs(1));
        let n = count.load(Ordering::SeqCst);
        assert!(n >= 3, "{n}");
        thread::sleep(Duration::from_millis(50));
        assert_eq!(count.load(Ordering::SeqCst), n);
    }
}
