// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The library's log lines (§6.9, C3), read through a global `tracing` subscriber.

mod common;

use std::fmt;
use std::sync::{Mutex, MutexGuard, OnceLock, PoisonError};
use std::time::{Duration, Instant};

use common::{config, slack, test_set};
use tracing::field::{Field, Visit};
use tracing::span::{Attributes, Id, Record};
use tracing::{Event, Level, Metadata, Subscriber};
use wasmkernel_sandbox::{Config, Error, Sandboxes};

/// One INFO event: its message and its `stream` field.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Line {
    message: String,
    stream: Option<String>,
}

static LINES: Mutex<Vec<Line>> = Mutex::new(Vec::new());

struct Recorder;

#[derive(Default)]
struct Fields {
    message: String,
    stream: Option<String>,
}

impl Visit for Fields {
    fn record_str(&mut self, field: &Field, value: &str) {
        match field.name() {
            "message" => self.message = value.into(),
            "stream" => self.stream = Some(value.into()),
            _ => {}
        }
    }

    fn record_debug(&mut self, field: &Field, value: &dyn fmt::Debug) {
        match field.name() {
            "message" => self.message = format!("{value:?}"),
            "stream" => self.stream = Some(format!("{value:?}")),
            _ => {}
        }
    }
}

impl Subscriber for Recorder {
    fn enabled(&self, metadata: &Metadata<'_>) -> bool {
        *metadata.level() <= Level::INFO
    }

    fn new_span(&self, _: &Attributes<'_>) -> Id {
        Id::from_u64(1)
    }

    fn record(&self, _: &Id, _: &Record<'_>) {}

    fn record_follows_from(&self, _: &Id, _: &Id) {}

    fn event(&self, event: &Event<'_>) {
        if *event.metadata().level() != Level::INFO {
            return;
        }
        let mut fields = Fields::default();
        event.record(&mut fields);
        let line = Line {
            message: fields.message,
            stream: fields.stream,
        };
        lock(&LINES).push(line);
    }

    fn enter(&self, _: &Id) {}

    fn exit(&self, _: &Id) {}
}

fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(PoisonError::into_inner)
}

/// Runs one test at a time from an empty record, with the recorder installed.
fn serial() -> MutexGuard<'static, ()> {
    static ONE: Mutex<()> = Mutex::new(());
    static INSTALLED: OnceLock<()> = OnceLock::new();
    let guard = lock(&ONE);
    INSTALLED.get_or_init(|| tracing::subscriber::set_global_default(Recorder).unwrap());
    lock(&LINES).clear();
    guard
}

/// The recorded lines that start with `prefix: `.
fn lines(prefix: &str) -> Vec<Line> {
    let start = format!("{prefix}: ");
    lock(&LINES)
        .iter()
        .filter(|l| l.message.starts_with(&start))
        .cloned()
        .collect()
}

fn sandboxes(edit: impl FnOnce(&mut Config)) -> Option<Sandboxes> {
    let set = test_set()?;
    let mut c = config(&set);
    edit(&mut c);
    Some(Sandboxes::new(c).unwrap())
}

/// Checks the three lines of a base built with prepare `echo x`.
fn assert_three_steps(prefix: &str) {
    let lines = lines(prefix);
    let messages: Vec<&str> = lines.iter().map(|l| l.message.as_str()).collect();
    let [building, prepare, ready] = messages[..] else {
        panic!("not three lines: {lines:#?}");
    };
    assert_eq!(
        building,
        format!("{prefix}: building the base (first open): boot, prepare, save")
    );
    assert_eq!(prepare, format!("{prefix}: base: prepare: x"));
    assert_eq!(lines[1].stream.as_deref(), Some("stdout"));
    assert!(
        ready.starts_with(&format!("{prefix}: the base is ready after ")) && ready.ends_with(" s"),
        "{ready}"
    );
    let all = lock(&LINES);
    let preparing = all
        .iter()
        .filter(|l| l.message.contains("base: prepare:"))
        .count();
    assert_eq!(preparing, 1, "{all:#?}");
}

#[test]
fn the_base_logs_only_its_three_steps() {
    let _one = serial();
    let Some(sbs) = sandboxes(|c| c.prepare = "echo x".into()) else {
        return;
    };
    sbs.open("a").unwrap();
    assert_three_steps("wasmkernel-sandbox");
    assert_eq!(sbs.stats().bases_built, 1);
    sbs.shutdown();
}

#[test]
fn the_prefix_is_the_configs() {
    let _one = serial();
    let Some(sbs) = sandboxes(|c| {
        c.prepare = "echo x".into();
        c.log_prefix = "wasmcloud-sandbox".into();
    }) else {
        return;
    };
    sbs.prepare().unwrap();
    assert_three_steps("wasmcloud-sandbox");
    assert_eq!(lines("wasmkernel-sandbox"), []);
    sbs.shutdown();
}

#[test]
fn a_failing_prepare_keeps_its_stderr_tail() {
    let _one = serial();
    let Some(sbs) = sandboxes(|c| c.prepare = "echo out; echo bad >&2; exit 3".into()) else {
        return;
    };
    for _ in 0..2 {
        let Err(Error::Other(text)) = sbs.open("a") else {
            panic!("the open did not fail");
        };
        assert!(text.contains("base: prepare failed (exit 3)"), "{text}");
        assert!(text.contains("bad"), "{text}");
    }
    let building = lines("wasmkernel-sandbox")
        .iter()
        .filter(|l| l.message.contains("building the base"))
        .count();
    assert_eq!(building, 2);
    assert_eq!(sbs.stats().bases_built, 2);
    assert_eq!(sbs.stats().live, 0);
    let messages: Vec<String> = lines("wasmkernel-sandbox")
        .into_iter()
        .map(|l| l.message)
        .collect();
    assert!(
        messages.contains(&"wasmkernel-sandbox: base: prepare: out".to_string()),
        "{messages:#?}"
    );
    sbs.shutdown();
}

#[test]
fn a_fork_logs_its_snapshot_and_start() {
    let _one = serial();
    let Some(sbs) = sandboxes(|_| {}) else {
        return;
    };
    let a = sbs.open("a").unwrap();
    a.fork("b").unwrap();
    let start = "wasmkernel-sandbox: fork a -> b: snapshot ";
    let forks: Vec<String> = lines("wasmkernel-sandbox")
        .into_iter()
        .map(|l| l.message)
        .filter(|m| m.contains(": fork "))
        .collect();
    let [line] = &forks[..] else {
        panic!("not one fork line: {forks:#?}");
    };
    let times = line
        .strip_prefix(start)
        .and_then(|t| t.strip_suffix(" ms"))
        .and_then(|t| t.split_once(" ms, start "));
    let Some((snapshot, started)) = times else {
        panic!("{line}");
    };
    let (snapshot, started): (u64, u64) = (snapshot.parse().unwrap(), started.parse().unwrap());
    eprintln!("FORK logged: snapshot {snapshot} ms, start {started} ms");
    sbs.shutdown();
}

#[test]
fn a_prepare_past_its_time_limit_is_killed() {
    let _one = serial();
    let Some(sbs) = sandboxes(|c| {
        c.prepare = "echo start; sleep 30".into();
        c.prepare_time_limit = Duration::from_secs(2);
    }) else {
        return;
    };
    let began = Instant::now();
    let Err(Error::Other(text)) = sbs.open("a") else {
        panic!("the open did not fail");
    };
    let took = began.elapsed();
    assert!(
        text.contains("base: prepare failed (time limit 2 s)"),
        "{text}"
    );
    assert!(took < slack(Duration::from_secs(15)), "{took:?}");
    assert!(
        lines("wasmkernel-sandbox")
            .iter()
            .any(|l| l.message == "wasmkernel-sandbox: base: prepare: start")
    );
    sbs.shutdown();
}
