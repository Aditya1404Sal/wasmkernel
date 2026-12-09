// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The memory-map budget (§6.12): what one sandbox may map, the cap `vm.max_map_count` puts on one
//! `Sandboxes`, and one counter per process that every `Sandboxes` reserves its machines in, so that
//! together they never pass the limit.

use std::sync::Mutex;

use crate::config::{Config, MapShare};
use crate::error::{Error, Limit};
use crate::slot::lock;

/// A busy sandbox's threads and memory: 512 up to 4 CPUs, then 32 more per CPU (C4).
const BASE_MIN: u64 = 512;
const BASE_FIXED: u64 = 384;
const BASE_PER_CPU: u64 = 32;
/// Mappings one JIT module holds until the next JIT reset (2.0 to 2.2 measured).
const PER_JIT_MODULE: u64 = 3;
/// Mappings one guest task holds (2.4 to 2.8 measured).
const PER_TASK: u64 = 3;
/// `Auto` keeps a tenth of `vm.max_map_count` for the rest of the process, and at least this.
const AUTO_KEEP_MIN: u64 = 1024;

/// The mappings one sandbox may take: `max(512, 384 + 32 x cpus) + 3 x jit_budget + 3 x max_tasks`.
pub fn sandbox_budget(cpus: u32, jit_budget: u32, max_tasks: u32) -> u64 {
    let base = BASE_MIN.max(BASE_FIXED + BASE_PER_CPU * u64::from(cpus));
    base + PER_JIT_MODULE * u64::from(jit_budget) + PER_TASK * u64::from(max_tasks)
}

/// The override, else `/proc/sys/vm/max_map_count` on Linux; None elsewhere or unreadable.
pub fn read_max_map_count() -> Option<u64> {
    let forced = lock(&COUNTER).forced;
    forced.or_else(proc_max_map_count)
}

#[cfg(target_os = "linux")]
fn proc_max_map_count() -> Option<u64> {
    let text = std::fs::read_to_string("/proc/sys/vm/max_map_count").ok()?;
    text.trim().parse().ok()
}

#[cfg(not(target_os = "linux"))]
fn proc_max_map_count() -> Option<u64> {
    None
}

/// How many sandboxes of `budget` fit in `max_map_count` beside what `share` keeps for the rest of
/// the process: `Auto` a tenth (at least 1,024), `Reserve(r)` r. `Off` sets no cap.
pub fn cap(max_map_count: u64, share: MapShare, budget: u64) -> Option<u64> {
    let kept = kept(max_map_count, share)?;
    Some(max_map_count.saturating_sub(kept) / budget.max(1))
}

fn kept(max_map_count: u64, share: MapShare) -> Option<u64> {
    match share {
        MapShare::Auto => Some((max_map_count / 10).max(AUTO_KEEP_MIN)),
        MapShare::Reserve(r) => Some(r),
        MapShare::Off => None,
    }
}

/// The mappings that every `Sandboxes` of this process has reserved now.
pub fn reserved() -> u64 {
    lock(&COUNTER).reserved
}

/// Read in place of `/proc/sys/vm/max_map_count` (None: the real one), so tests run anywhere.
#[doc(hidden)]
pub fn override_max_map_count(n: Option<u64>) {
    lock(&COUNTER).forced = n;
}

static COUNTER: Mutex<Counter> = Mutex::new(Counter::new());

/// The process's reservations and its limit.
struct Counter {
    reserved: u64,
    /// `vm.max_map_count` as the last `Sandboxes` with a share read it.
    max_map_count: Option<u64>,
    /// The largest share any `Sandboxes` asked to keep for the rest of the process.
    kept: u64,
    forced: Option<u64>,
}

impl Counter {
    const fn new() -> Counter {
        Counter {
            reserved: 0,
            max_map_count: None,
            kept: 0,
            forced: None,
        }
    }

    /// None while no `Sandboxes` asked for a share: it counts and never refuses.
    fn limit(&self) -> Option<u64> {
        self.max_map_count.map(|n| n.saturating_sub(self.kept))
    }

    fn take(&mut self, budget: u64) -> Result<(), Error> {
        let next = self.reserved.saturating_add(budget);
        if self.limit().is_some_and(|limit| next > limit) {
            return Err(Error::LimitReached(Limit::MapCount));
        }
        self.reserved = next;
        Ok(())
    }

    fn give_back(&mut self, budget: u64) {
        self.reserved = self.reserved.saturating_sub(budget);
    }

    fn share(&mut self, share: Share) {
        self.max_map_count = Some(share.max_map_count);
        self.kept = self.kept.max(share.kept);
    }
}

/// What a `Sandboxes` asks the counter to keep for the rest of the process.
#[derive(Debug, Clone, Copy)]
pub(crate) struct Share {
    max_map_count: u64,
    kept: u64,
}

/// The budget of each sandbox of `cfg`.
pub(crate) fn budget_of(cfg: &Config) -> u64 {
    sandbox_budget(cfg.cpus, cfg.limits.jit_budget, cfg.limits.max_tasks)
}

/// `new`'s cap where `vm.max_map_count` is known: a cap below `max_sandboxes` lowers it with one
/// warn line, a cap of 0 is `Config`. The share is for `register` once `new` succeeds.
pub(crate) fn cap_max_sandboxes(cfg: &mut Config) -> Result<Option<Share>, Error> {
    let Some(n) = read_max_map_count() else {
        return Ok(None);
    };
    let budget = budget_of(cfg);
    let (Some(fits), Some(kept)) = (cap(n, cfg.maps, budget), kept(n, cfg.maps)) else {
        return Ok(None);
    };
    if fits == 0 {
        return Err(Error::Config(format!(
            "maps: vm.max_map_count {n} leaves room for no sandbox: each may map {budget} \
             mappings beside the {kept} kept for the rest of the process; raise it \
             (sysctl vm.max_map_count=262144)"
        )));
    }
    let m = cfg.limits.max_sandboxes;
    if let Ok(fits) = usize::try_from(fits)
        && fits < m
    {
        tracing::warn!(
            "{}: max_sandboxes {m} lowered to {fits} by vm.max_map_count {n}",
            cfg.log_prefix
        );
        cfg.limits.max_sandboxes = fits;
    }
    Ok(Some(Share {
        max_map_count: n,
        kept,
    }))
}

/// The process's limit becomes `vm.max_map_count` less the largest share asked so far.
pub(crate) fn register(share: Share) {
    lock(&COUNTER).share(share);
}

/// Reserves `budget` for a machine about to start; past the limit, `LimitReached(MapCount)`.
pub(crate) fn take(budget: u64) -> Result<(), Error> {
    lock(&COUNTER).take(budget)
}

/// Gives back what a stopped or ended machine reserved.
pub(crate) fn give_back(budget: u64) {
    lock(&COUNTER).give_back(budget);
}

/// A reservation given back when it drops.
pub(crate) struct Reservation(u64);

impl Reservation {
    pub(crate) fn take(budget: u64) -> Result<Reservation, Error> {
        take(budget)?;
        Ok(Reservation(budget))
    }
}

impl Drop for Reservation {
    fn drop(&mut self) {
        give_back(self.0);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Linux's default `vm.max_map_count`, and a large one.
    const N_DEFAULT: u64 = 65_530;
    const N_LARGE: u64 = 1_048_576;

    fn at_defaults(cpus: u32) -> u64 {
        sandbox_budget(cpus, 2048, 512)
    }

    #[test]
    fn the_budget_follows_c4() {
        for cpus in [1, 2, 4] {
            assert_eq!(at_defaults(cpus), 8_192, "{cpus}");
        }
        assert_eq!(at_defaults(8), 8_320);
        assert_eq!(at_defaults(16), 8_576);
    }

    #[test]
    fn auto_caps_at_the_specs_figures() {
        let auto = |n, cpus| cap(n, MapShare::Auto, at_defaults(cpus));
        for cpus in 1..=8 {
            assert_eq!(auto(N_DEFAULT, cpus), Some(7), "{cpus}");
        }
        assert_eq!(auto(N_DEFAULT, 16), Some(6));
        for cpus in 1..=4 {
            assert_eq!(auto(N_LARGE, cpus), Some(115), "{cpus}");
        }
        assert_eq!(auto(N_LARGE, 8), Some(113));
        assert_eq!(auto(N_LARGE, 16), Some(110));
    }

    #[test]
    fn reserve_and_off() {
        assert_eq!(cap(9_192, MapShare::Reserve(1000), at_defaults(1)), Some(1));
        assert_eq!(cap(9_192, MapShare::Off, at_defaults(1)), None);
    }

    #[test]
    fn the_counter_refuses_only_past_its_limit() {
        let mut c = Counter::new();
        for _ in 0..10 {
            c.take(8_192).unwrap();
        }
        assert_eq!(c.reserved, 81_920, "no limit: it counts and never refuses");
        for _ in 0..10 {
            c.give_back(8_192);
        }
        c.share(Share {
            max_map_count: 28_000,
            kept: 2_800,
        });
        c.share(Share {
            max_map_count: 28_000,
            kept: 1_024,
        });
        assert_eq!(c.limit(), Some(25_200), "the largest share is kept");
        for _ in 0..3 {
            c.take(8_192).unwrap();
        }
        assert_eq!(c.take(8_192), Err(Error::LimitReached(Limit::MapCount)));
        assert_eq!(c.reserved, 3 * 8_192);
        c.give_back(8_192);
        c.take(8_192).unwrap();
    }
}
