// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Usage records for billing: JSON lines in `<state_dir>/usage/YYYY-MM-DD.jsonl`, the UTC day
//! of the service's clock. One line per create, delete, keep and run, and a `sample` of each
//! live sandbox every minute: `{"at", "event", "account", "environment", "host", "name", "cpus",
//! "memory_mib", "disk_mib", "duration_ms"?, "kept_bytes"?}`, `at` in Unix seconds.

use std::fs::{self, OpenOptions};
use std::io::{self, Write};
use std::os::unix::fs::{DirBuilderExt, OpenOptionsExt};
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::time::{Duration, SystemTime, UNIX_EPOCH};

use serde::Serialize;

use crate::registry::Entry;
use crate::service::Service;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Event {
    Create,
    Delete,
    Keep,
    Run,
    Sample,
}

impl Event {
    fn name(self) -> &'static str {
        match self {
            Event::Create => "create",
            Event::Delete => "delete",
            Event::Keep => "keep",
            Event::Run => "run",
            Event::Sample => "sample",
        }
    }
}

/// One line, its fields in the documented order.
#[derive(Serialize)]
struct Line<'a> {
    at: u64,
    event: &'static str,
    account: &'a str,
    environment: &'a str,
    host: &'a str,
    name: &'a str,
    cpus: u32,
    memory_mib: u64,
    disk_mib: u32,
    #[serde(skip_serializing_if = "Option::is_none")]
    duration_ms: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    kept_bytes: Option<u64>,
}

/// Appends the lines, one at a time.
pub struct Recorder {
    dir: PathBuf,
    one: Mutex<()>,
}

impl Recorder {
    pub fn new(state_dir: &Path) -> Recorder {
        Recorder {
            dir: state_dir.join("usage"),
            one: Mutex::new(()),
        }
    }

    /// Appends a line about `entry` to the day's file. A failure is logged: the call it records
    /// stands.
    pub fn record(
        &self,
        at: SystemTime,
        event: Event,
        entry: &Entry,
        duration: Option<Duration>,
        kept_bytes: Option<u64>,
    ) {
        let at = at.duration_since(UNIX_EPOCH).map_or(0, |d| d.as_secs());
        let line = Line {
            at,
            event: event.name(),
            account: &entry.account,
            environment: &entry.environment,
            host: &entry.host,
            name: &entry.name,
            cpus: entry.profile.cpus,
            memory_mib: entry.profile.memory_mib,
            disk_mib: entry.profile.disk_mib,
            duration_ms: duration.map(|d| u64::try_from(d.as_millis()).unwrap_or(u64::MAX)),
            kept_bytes,
        };
        let file = self.dir.join(format!("{}.jsonl", utc_date(at)));
        if let Err(e) = self.append(&file, &line) {
            eprintln!(
                "wasmkernel-server: warning: a usage line was not written to {}: {e}",
                file.display()
            );
        }
    }

    fn append(&self, file: &Path, line: &Line<'_>) -> io::Result<()> {
        let mut bytes = serde_json::to_vec(line).map_err(io::Error::other)?;
        bytes.push(b'\n');
        let _one = self.one.lock().unwrap_or_else(|e| e.into_inner());
        fs::DirBuilder::new()
            .recursive(true)
            .mode(0o700)
            .create(&self.dir)?;
        let mut f = OpenOptions::new()
            .append(true)
            .create(true)
            .mode(0o600)
            .open(file)?;
        f.write_all(&bytes)
    }
}

/// A `sample` line for each live sandbox (each temporary one, and each kept one whose machine
/// runs), with a kept one's kept bytes. The binary calls it every minute.
pub fn sample(svc: &Service) {
    svc.sample_usage();
}

/// `YYYY-MM-DD` of `secs` after 1970, in UTC (the civil-from-days algorithm).
fn utc_date(secs: u64) -> String {
    let z = (secs / 86_400) as i64 + 719_468;
    let era = z.div_euclid(146_097);
    let doe = z.rem_euclid(146_097);
    let yoe = (doe - doe / 1_460 + doe / 36_524 - doe / 146_096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let day = doy - (153 * mp + 2) / 5 + 1;
    let month = if mp < 10 { mp + 3 } else { mp - 9 };
    let year = yoe + era * 400 + i64::from(month <= 2);
    format!("{year:04}-{month:02}-{day:02}")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_day_is_the_utc_date() {
        assert_eq!(utc_date(0), "1970-01-01");
        assert_eq!(utc_date(86_399), "1970-01-01");
        assert_eq!(utc_date(86_400), "1970-01-02");
        assert_eq!(utc_date(951_782_400), "2000-02-29");
        assert_eq!(utc_date(951_868_800), "2000-03-01");
        assert_eq!(utc_date(1_700_000_000), "2023-11-14");
        assert_eq!(utc_date(1_766_000_000), "2025-12-17");
        assert_eq!(utc_date(4_107_542_399), "2100-02-28");
        assert_eq!(utc_date(4_107_542_400), "2100-03-01");
    }
}
