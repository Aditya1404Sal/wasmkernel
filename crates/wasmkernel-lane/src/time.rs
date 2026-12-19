// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Time on the lane: the guest's CNTVCT_EL0 is the host's mach counter minus one
//! vtimer offset per machine, and the time map turns it into the kernel's clock.

use std::sync::{Mutex, OnceLock, PoisonError};

#[repr(C)]
#[derive(Default)]
struct MachTimebase {
    numer: u32,
    denom: u32,
}

unsafe extern "C" {
    fn mach_absolute_time() -> u64;
    fn mach_timebase_info(info: *mut MachTimebase) -> i32;
}

/// The host counter: `mach_absolute_time`, which HVF's vtimer offset is relative to (hv_vcpu.h).
pub(crate) fn host_ticks() -> u64 {
    // SAFETY: no arguments, no side effects.
    unsafe { mach_absolute_time() }
}

/// The guest's CNTVCT_EL0 now, for a vCPU made with vtimer `offset`.
pub(crate) fn counter_now(offset: u64) -> u64 {
    host_ticks().wrapping_sub(offset)
}

/// The counter's frequency, CNTFRQ_EL0 (24 MHz on Apple Silicon); the engine only converts.
#[cfg(test)]
pub(crate) fn counter_hz() -> u64 {
    timebase().hz()
}

/// ns = ticks * numer / denom (125/3 on Apple Silicon, whose counter runs at 24 MHz).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Timebase {
    numer: u64,
    denom: u64,
}

pub(crate) fn timebase() -> Timebase {
    static TB: OnceLock<Timebase> = OnceLock::new();
    *TB.get_or_init(|| {
        let mut tb = MachTimebase::default();
        // SAFETY: a valid out-pointer.
        let rc = unsafe { mach_timebase_info(&mut tb) };
        if rc != 0 || tb.numer == 0 || tb.denom == 0 {
            // Never seen; nanosecond ticks keep the arithmetic defined.
            return Timebase { numer: 1, denom: 1 };
        }
        Timebase {
            numer: u64::from(tb.numer),
            denom: u64::from(tb.denom),
        }
    })
}

impl Timebase {
    pub(crate) fn ticks_to_ns(self, ticks: u64) -> u64 {
        match ticks.checked_mul(self.numer) {
            Some(p) => p / self.denom,
            None => sat(u128::from(ticks) * u128::from(self.numer) / u128::from(self.denom)),
        }
    }

    /// Ticks that last at least `ns`.
    pub(crate) fn ns_to_ticks_ceil(self, ns: u64) -> u64 {
        match ns.checked_mul(self.denom) {
            Some(p) => p.div_ceil(self.numer),
            None => sat((u128::from(ns) * u128::from(self.denom)).div_ceil(u128::from(self.numer))),
        }
    }

    fn ns_to_ticks_floor(self, ns: u64) -> u64 {
        sat(u128::from(ns) * u128::from(self.denom) / u128::from(self.numer))
    }

    #[cfg(test)]
    fn hz(self) -> u64 {
        1_000_000_000 * self.denom / self.numer
    }

    /// ns per tick as mult / 2^shift, rounded down so a map never runs ahead of the clock, with
    /// the largest shift whose mult fits 32 bits.
    pub(crate) fn mult_shift(self) -> (u32, u32) {
        for shift in (0..=32u32).rev() {
            let mult = (u128::from(self.numer) << shift) / u128::from(self.denom);
            if let Ok(m) = u32::try_from(mult) {
                return (m, shift);
            }
        }
        (0, 0)
    }
}

fn sat(v: u128) -> u64 {
    u64::try_from(v).unwrap_or(u64::MAX)
}

/// The kernel's 24 bytes (wasmkernel:cpu's `time-map`): the counter read `counter` when the clock
/// read `ns`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct TimeMap {
    pub(crate) counter: u64,
    pub(crate) ns: u64,
    pub(crate) mult: u32,
    pub(crate) shift: u32,
}

impl TimeMap {
    pub(crate) fn to_bytes(self) -> [u8; 24] {
        let mut b = [0; 24];
        b[0..8].copy_from_slice(&self.counter.to_le_bytes());
        b[8..16].copy_from_slice(&self.ns.to_le_bytes());
        b[16..20].copy_from_slice(&self.mult.to_le_bytes());
        b[20..24].copy_from_slice(&self.shift.to_le_bytes());
        b
    }
}

/// A counter reading, a clock reading taken between two counter reads, and their window in
/// ticks. A still counter (window 0) pins the clock read to its tick; else the tightest midpoint.
fn reading(clock_ns: &dyn Fn() -> u64) -> (u64, u64, u64) {
    reading_from(&mut host_ticks, clock_ns)
}

/// `reading` with any counter, so the stop rule can be tested with scripted ticks.
fn reading_from(counter: &mut dyn FnMut() -> u64, clock_ns: &dyn Fn() -> u64) -> (u64, u64, u64) {
    let mut best = (u64::MAX, 0, 0);
    for _ in 0..32 {
        let c1 = counter();
        let ns = clock_ns();
        let w = counter().wrapping_sub(c1);
        if w < best.0 {
            best = (w, c1.wrapping_add(w / 2), ns);
        }
        if w == 0 {
            break;
        }
    }
    (best.1, best.2, best.0)
}

struct State {
    /// CNTVCT_EL0 = host_ticks() - offset, for every vCPU of the machine.
    offset: u64,
    /// vCPUs made with `offset` and not yet destroyed.
    live: u32,
    /// No time map has set `offset` since the last vCPU went.
    stale: bool,
    /// A map has set `offset` once: a new one may only move the counter forward.
    set: bool,
}

/// The machine's one vtimer offset. The first map after every vCPU is gone sets it so the
/// counter reads the clock's ns * hz / 10^9, so it follows the machine clock across snapshots,
/// and never goes back within one machine (a restore opens a new lane); while vCPUs live, maps
/// absorb shifts.
pub(crate) struct TimeBase {
    s: Mutex<State>,
}

impl TimeBase {
    pub(crate) fn new() -> TimeBase {
        TimeBase {
            // Until a map sets it, the guest reads the host counter itself.
            s: Mutex::new(State {
                offset: 0,
                live: 0,
                stale: true,
                set: false,
            }),
        }
    }

    fn state(&self) -> std::sync::MutexGuard<'_, State> {
        self.s.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// A vCPU is made: the offset it must use. Pair with `detach` when it is destroyed.
    pub(crate) fn attach(&self) -> u64 {
        let mut s = self.state();
        s.live = s.live.saturating_add(1);
        s.offset
    }

    pub(crate) fn detach(&self) {
        let mut s = self.state();
        s.live = s.live.saturating_sub(1);
        if s.live == 0 {
            s.stale = true;
        }
    }

    /// The time map at this instant, in `clock_ns`'s units.
    pub(crate) fn map(&self, clock_ns: &dyn Fn() -> u64) -> TimeMap {
        let tb = timebase();
        let (host, ns, _) = reading(clock_ns);
        let mut s = self.state();
        if s.live == 0 && s.stale {
            let new = host.wrapping_sub(tb.ns_to_ticks_floor(ns));
            // A larger offset is a smaller counter: keep the old one then.
            if !s.set || (new.wrapping_sub(s.offset) as i64) <= 0 {
                s.offset = new;
            }
            (s.set, s.stale) = (true, false);
        }
        let (mult, shift) = tb.mult_shift();
        TimeMap {
            counter: host.wrapping_sub(s.offset),
            ns,
            mult,
            shift,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Instant;

    const APPLE: Timebase = Timebase {
        numer: 125,
        denom: 3,
    };

    #[test]
    fn this_mac_counts_24_mhz() {
        let tb = timebase();
        assert_eq!(tb, APPLE, "Apple Silicon's mach timebase");
        assert_eq!(counter_hz(), 24_000_000, "Apple Silicon's 24 MHz counter");
    }

    #[test]
    fn mult_rounds_down_with_the_largest_shift() {
        for tb in [
            APPLE,
            Timebase { numer: 1, denom: 1 },
            Timebase {
                numer: 1_000_000_000,
                denom: 19_200_000,
            },
        ] {
            let (mult, shift) = tb.mult_shift();
            let (m, n, d) = (u128::from(mult), u128::from(tb.numer), u128::from(tb.denom));
            assert!(m * d <= n << shift, "{tb:?}: overestimates");
            assert!((m + 1) * d > n << shift, "{tb:?}: not the closest below");
            assert!(
                shift == 32 || (n << (shift + 1)) / d > u128::from(u32::MAX),
                "{tb:?}: a larger shift fits"
            );
        }
        assert_eq!(APPLE.mult_shift(), (2_796_202_666, 26));
    }

    #[test]
    fn conversions_round_as_named() {
        assert_eq!(APPLE.ns_to_ticks_ceil(200_000), 4800);
        assert_eq!(APPLE.ns_to_ticks_ceil(1), 1);
        assert_eq!(APPLE.ns_to_ticks_ceil(42), 2);
        assert_eq!(APPLE.ticks_to_ns(4800), 200_000);
        assert_eq!(APPLE.ticks_to_ns(1), 41);
        // A slice's ticks always last its whole budget.
        for ns in [1, 41, 42, 199_999, 200_000, 200_001, u64::MAX / 3, u64::MAX] {
            let t = APPLE.ns_to_ticks_ceil(ns);
            assert!(APPLE.ticks_to_ns(t) >= ns || t == u64::MAX, "{ns}");
        }
        assert_eq!(
            u128::from(APPLE.ns_to_ticks_ceil(u64::MAX)),
            (u128::from(u64::MAX) * 3).div_ceil(125)
        );
    }

    #[test]
    fn the_first_map_sets_one_offset_for_every_vcpu() {
        let t = TimeBase::new();
        let base = 1u64 << 60;
        let t0 = Instant::now();
        let clock = move || base + t0.elapsed().as_nanos() as u64;
        let m = t.map(&clock);
        let off = t.attach();
        assert_eq!(t.attach(), off, "a second vCPU shares it");
        let hz = u128::from(counter_hz());
        let want = u128::from(m.ns) * hz / 1_000_000_000;
        assert!(u128::from(m.counter).abs_diff(want) <= 1, "{m:?}");
        // A clock shift while vCPUs live: the offset stays, the map absorbs the shift.
        let shifted = move || clock() + 5_000_000_000;
        let later = t.map(&shifted);
        assert_eq!(t.attach(), off);
        let at = later.ns - m.ns;
        assert!(at >= 5_000_000_000, "{m:?} {later:?}");
        // Every vCPU gone: the next map follows the clock again.
        for _ in 0..3 {
            t.detach();
        }
        let again = t.map(&shifted);
        let want = u128::from(again.ns) * hz / 1_000_000_000;
        assert!(u128::from(again.counter).abs_diff(want) <= 1, "{again:?}");
        assert_ne!(t.attach(), off);
    }

    /// A reading from a scripted counter: windows of `ticks` pairs, the clock counting tries.
    fn scripted(ticks: &[(u64, u64)]) -> (u64, u64, u64) {
        let mut seq = ticks.iter().flat_map(|&(a, b)| [a, b]);
        let tries = std::cell::Cell::new(0u64);
        let clock = || {
            tries.set(tries.get() + 1);
            1000 * tries.get()
        };
        reading_from(&mut || seq.next().unwrap_or(0), &clock)
    }

    #[test]
    fn a_still_counter_wins_over_a_one_tick_window() {
        // A one-tick window's midpoint can be a tick ahead: a later still reading replaces it.
        assert_eq!(scripted(&[(100, 101), (200, 200)]), (200, 2000, 0));
        assert_eq!(scripted(&[(100, 100), (200, 201)]), (100, 1000, 0));
        // No still try in 32: the tightest window's midpoint.
        let mut w = vec![(10, 13); 32];
        w[5] = (50, 52);
        assert_eq!(scripted(&w), (51, 6000, 2));
    }

    /// With the real counter: a still reading never converts a later counter ahead of the clock,
    /// and a midpoint at most half its window (rounded up).
    #[test]
    fn a_map_is_never_ahead_of_the_clock() {
        let t0 = Instant::now();
        let clock = move || 5_000_000_000 + t0.elapsed().as_nanos() as u64;
        let tb = timebase();
        let (mult, shift) = tb.mult_shift();
        let (n, mut fallback, mut ahead) = (10_000, 0, 0);
        for i in 0..n {
            let (counter, ns, w) = reading(&clock);
            let later = host_ticks();
            let now = clock();
            let at = ns + ((u128::from(later - counter) * u128::from(mult)) >> shift) as u64;
            // The clock counts the same ticks (Instant is mach_absolute_time here): a still
            // reading is exact, so no slack.
            let slack = if w == 0 {
                0
            } else {
                tb.ticks_to_ns(w.div_ceil(2)) + 1
            };
            assert!(
                at <= now + slack,
                "read {i}: window {w}, map {at} ns, clock {now} ns"
            );
            fallback += u32::from(w > 0);
            ahead += u32::from(at > now);
        }
        println!(
            "{n} readings: {fallback} fell back to a midpoint, {ahead} ahead (all of them midpoints)"
        );
    }

    /// Every vCPU gone, a map whose clock reads less than the counter's (rounding, a reading's
    /// window) keeps the old offset; a clock ahead of it (a hold's catch-up) moves it on.
    #[test]
    fn a_new_offset_never_steps_the_counter_back() {
        let t = TimeBase::new();
        t.map(&|| 5_000_000_000);
        let first = t.attach();
        t.detach();
        t.map(&|| 4_000_000_000);
        assert_eq!(
            t.attach(),
            first,
            "a clock 1 s behind steps the counter back"
        );
        t.detach();
        t.map(&|| 9_000_000_000);
        let later = t.attach();
        let ahead = counter_now(later).wrapping_sub(counter_now(first));
        assert!(
            (3 * 24_000_000..5 * 24_000_000).contains(&ahead),
            "a clock 4 s ahead: {ahead} ticks"
        );
    }

    #[test]
    fn a_second_map_before_any_vcpu_keeps_the_offset() {
        let t = TimeBase::new();
        t.map(&|| 3_000_000_000);
        let off = t.state().offset;
        // A clock shift between two maps before the first vCPU: absorbed by the map, as later.
        let m = t.map(&|| 9_000_000_000);
        assert_eq!(t.attach(), off);
        assert_eq!(m.ns, 9_000_000_000);
        let now = counter_now(t.state().offset);
        assert!(
            now - m.counter < 24_000,
            "{m:?}: read with the first offset"
        );
    }
}
