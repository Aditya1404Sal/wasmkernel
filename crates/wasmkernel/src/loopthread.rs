// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The thread of a `mio` loop (the network's, the guest channel's) and its one stop protocol: a
//! flag, a wake, a wait of up to 2 s, else the thread is left running with a log line.

use std::io;
use std::sync::atomic::{AtomicBool, Ordering::Release};
use std::sync::{Arc, mpsc};
use std::thread::{self, JoinHandle};
use std::time::Duration;

use mio::Waker;

use crate::disk::Log;

/// How long a stop waits for the thread before it leaves it running.
const STOP_WAIT: Duration = Duration::from_secs(2);

/// A running loop thread. Dropping it stops the thread.
pub(crate) struct LoopThread {
    stop: Arc<AtomicBool>,
    waker: Arc<Waker>,
    /// The thread and the channel that closes when it ends.
    thread: Option<(JoinHandle<()>, mpsc::Receiver<()>)>,
    log: Log,
    /// The line a stop logs when the thread did not end within 2 s.
    stuck: &'static str,
}

impl LoopThread {
    /// Runs `body` on the thread `name`; `body` turns its loop until the flag it gets is set, then
    /// shuts it. `waker` wakes the loop's poll.
    pub(crate) fn spawn(
        name: &str,
        stuck: &'static str,
        waker: Arc<Waker>,
        log: Log,
        body: impl FnOnce(&AtomicBool) + Send + 'static,
    ) -> io::Result<LoopThread> {
        let stop = Arc::new(AtomicBool::new(false));
        let flag = stop.clone();
        let (done, ended) = mpsc::channel::<()>();
        let thread = thread::Builder::new().name(name.into()).spawn(move || {
            // Dropped after `body` and its loop, also in a panic, so a stop's wait covers the end.
            let _done = done;
            body(&flag);
        })?;
        Ok(LoopThread {
            stop,
            waker,
            thread: Some((thread, ended)),
            log,
            stuck,
        })
    }

    /// Ends the thread after its turn and waits up to 2 s for it; then leaves it with a log line.
    pub(crate) fn stop(&mut self) {
        let Some((thread, ended)) = self.thread.take() else {
            return;
        };
        self.stop.store(true, Release);
        let _ = self.waker.wake();
        match ended.recv_timeout(STOP_WAIT) {
            Err(mpsc::RecvTimeoutError::Timeout) => (self.log)(self.stuck),
            _ => {
                let _ = thread.join();
            }
        }
    }
}

impl Drop for LoopThread {
    fn drop(&mut self) {
        self.stop();
    }
}
