// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The machine's one monotonic clock, shared by every CPU. A restore sets it and a hold
//! advances it; it never runs backwards while CPUs run (S6).

use std::sync::Arc;
use std::sync::atomic::{AtomicI64, Ordering};
use std::time::{Duration, Instant};

struct ClockInner {
    t0: Instant,
    offset_ns: AtomicI64,
}

#[derive(Clone)]
pub(crate) struct MachineClock(Arc<ClockInner>);

impl MachineClock {
    pub(crate) fn new() -> MachineClock {
        MachineClock(Arc::new(ClockInner {
            t0: Instant::now(),
            offset_ns: AtomicI64::new(0),
        }))
    }

    fn elapsed_ns(&self) -> i64 {
        i64::try_from(self.0.t0.elapsed().as_nanos()).unwrap_or(i64::MAX)
    }

    /// `t0.elapsed() + offset`, saturating at 0. Lock-free.
    pub(crate) fn monotonic_ns(&self) -> u64 {
        let ns = self
            .elapsed_ns()
            .saturating_add(self.0.offset_ns.load(Ordering::Relaxed));
        u64::try_from(ns).unwrap_or(0)
    }

    #[allow(dead_code)] // used by the snapshot save
    pub(crate) fn monotonic_ms(&self) -> f64 {
        self.monotonic_ns() as f64 / 1e6
    }

    /// Only before any CPU runs (S6).
    #[allow(dead_code)] // used by the snapshot restore
    pub(crate) fn set_monotonic_ms(&self, ms: f64) {
        // A float to i64 cast saturates and maps NaN to 0.
        let want = (ms * 1e6) as i64;
        self.0
            .offset_ns
            .store(want.saturating_sub(self.elapsed_ns()), Ordering::Relaxed);
    }

    /// Only while every CPU is held (S6); adds.
    #[allow(dead_code)] // used by the hold's continue
    pub(crate) fn advance(&self, d: Duration) {
        let ns = i64::try_from(d.as_nanos()).unwrap_or(i64::MAX);
        let _ = self
            .0
            .offset_ns
            .fetch_update(Ordering::Relaxed, Ordering::Relaxed, |o| {
                Some(o.saturating_add(ns))
            });
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::thread;

    #[test]
    fn set_monotonic_continues_from_the_value() {
        let c = MachineClock::new();
        c.set_monotonic_ms(5000.0);
        let ms = c.monotonic_ms();
        assert!((5000.0..5050.0).contains(&ms), "{ms}");
    }

    #[test]
    fn advance_adds() {
        let c = MachineClock::new();
        let before = c.monotonic_ns();
        c.advance(Duration::from_secs(2));
        assert!(c.monotonic_ns() >= before + 2_000_000_000);
    }

    #[test]
    fn clones_share_one_offset() {
        let a = MachineClock::new();
        let b = a.clone();
        a.advance(Duration::from_secs(3));
        assert!(b.monotonic_ns() >= 3_000_000_000);
        b.set_monotonic_ms(10_000.0);
        assert!(a.monotonic_ms() >= 10_000.0);
    }

    #[test]
    fn a_negative_reading_saturates_at_zero() {
        let c = MachineClock::new();
        c.set_monotonic_ms(-5000.0);
        assert_eq!(c.monotonic_ns(), 0);
    }

    #[test]
    fn reads_never_decrease_while_another_thread_advances() {
        let c = MachineClock::new();
        let readers: Vec<_> = (0..4)
            .map(|_| {
                let c = c.clone();
                thread::spawn(move || {
                    let mut last = 0;
                    for _ in 0..100_000 {
                        let v = c.monotonic_ns();
                        assert!(v >= last, "{v} < {last}");
                        last = v;
                    }
                })
            })
            .collect();
        let w = {
            let c = c.clone();
            thread::spawn(move || {
                for _ in 0..1000 {
                    c.advance(Duration::from_millis(1));
                }
            })
        };
        w.join().unwrap();
        for r in readers {
            r.join().unwrap();
        }
    }
}
