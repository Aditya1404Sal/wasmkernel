// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Sandbox settings: defaults, the allowed range, rounding up to the steps, and the plan's caps.

use std::fmt;
use std::time::Duration;

use crate::config::{Plan, Templates};

const CPU_STEPS: &[u64] = &[1, 2, 4, 8, 16];
const MEMORY_STEPS: &[u64] = &[256, 512, 1024, 2048, 4096];
const DISK_STEPS: &[u64] = &[1024, 2048, 4096, 8192, 16384, 32768];
const IDLE_MINUTES: (u64, u64) = (1, 1440);
const TIME_LIMIT_MS: (u64, u64) = (1000, 1_800_000);
const DEFAULT_TIME_LIMIT: Duration = Duration::from_secs(60);
const DEFAULT_IDLE_MINUTES: u32 = 30;
const DEFAULT_TEMPLATE: &str = "minimal";
/// A create's settings when it asks for none.
pub const DEFAULT_CPUS: u32 = 2;
pub const DEFAULT_MEMORY_MIB: u64 = 512;
pub const DEFAULT_DISK_MIB: u32 = 1024;

#[derive(Debug, Clone, Default)]
pub struct Requested {
    pub template: Option<String>,
    pub cpus: Option<u32>,
    pub memory_mib: Option<u64>,
    pub disk_mib: Option<u32>,
    pub idle_minutes: Option<u32>,
    pub keep: bool,
    pub name: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Granted {
    pub template: String,
    pub cpus: u32,
    pub memory_mib: u64,
    pub disk_mib: u32,
    pub idle: Duration,
    pub keep: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SettingsError {
    OverCap {
        setting: &'static str,
        asked: u64,
        cap: u64,
    },
    OutOfRange {
        setting: &'static str,
        asked: u64,
        min: u64,
        max: u64,
    },
    UnknownTemplate(String),
    TemplateNotInPlan(String),
}

impl fmt::Display for SettingsError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::OverCap {
                setting,
                asked,
                cap,
            } => {
                write!(f, "{setting} {asked} is over the plan's cap of {cap}")
            }
            Self::OutOfRange {
                setting,
                asked,
                min,
                max,
            } => {
                write!(f, "{setting} {asked} is outside {min} to {max}")
            }
            Self::UnknownTemplate(name) => write!(f, "unknown template {name}"),
            Self::TemplateNotInPlan(name) => write!(f, "template {name} is not in the plan"),
        }
    }
}

impl std::error::Error for SettingsError {}

/// Checks the range, rounds up to the next step, then checks the plan's cap. A value not asked
/// for is `default`, lowered to the largest step at or below the cap.
fn pick(
    setting: &'static str,
    asked: Option<u64>,
    default: u64,
    steps: &[u64],
    cap: u64,
) -> Result<u64, SettingsError> {
    let asked = asked.unwrap_or_else(|| {
        let most = default.min(cap);
        steps
            .iter()
            .rev()
            .copied()
            .find(|&s| s <= most)
            .unwrap_or(steps[0])
    });
    let (min, max) = (steps[0], steps[steps.len() - 1]);
    if asked < min || asked > max {
        return Err(SettingsError::OutOfRange {
            setting,
            asked,
            min,
            max,
        });
    }
    let rounded = steps.iter().copied().find(|&s| s >= asked).unwrap_or(max);
    if rounded > cap {
        return Err(SettingsError::OverCap {
            setting,
            asked: rounded,
            cap,
        });
    }
    Ok(rounded)
}

pub fn grant(
    req: &Requested,
    plan: &Plan,
    templates: &Templates,
) -> Result<Granted, SettingsError> {
    let template = req.template.as_deref().unwrap_or(DEFAULT_TEMPLATE);
    if !templates.contains_key(template) {
        return Err(SettingsError::UnknownTemplate(template.to_string()));
    }
    if !plan.templates.iter().any(|t| t == template) {
        return Err(SettingsError::TemplateNotInPlan(template.to_string()));
    }
    let cpus = pick(
        "cpus",
        req.cpus.map(u64::from),
        DEFAULT_CPUS.into(),
        CPU_STEPS,
        plan.max_cpus.into(),
    )?;
    let memory_mib = pick(
        "memory_mib",
        req.memory_mib,
        DEFAULT_MEMORY_MIB,
        MEMORY_STEPS,
        plan.max_memory_mib,
    )?;
    let disk_mib = pick(
        "disk_mib",
        req.disk_mib.map(u64::from),
        DEFAULT_DISK_MIB.into(),
        DISK_STEPS,
        plan.max_disk_mib.into(),
    )?;
    let (min, max) = IDLE_MINUTES;
    let cap = plan.max_idle_secs / 60;
    // A default over the plan's cap is lowered to the cap.
    let minutes = req.idle_minutes.map_or_else(
        || u64::from(DEFAULT_IDLE_MINUTES).min(cap).max(min),
        u64::from,
    );
    if minutes < min || minutes > max {
        return Err(SettingsError::OutOfRange {
            setting: "idle_minutes",
            asked: minutes,
            min,
            max,
        });
    }
    if minutes > cap {
        return Err(SettingsError::OverCap {
            setting: "idle_minutes",
            asked: minutes,
            cap,
        });
    }
    Ok(Granted {
        template: template.to_string(),
        cpus: cpus as u32,
        memory_mib,
        disk_mib: disk_mib as u32,
        idle: Duration::from_secs(minutes * 60),
        keep: req.keep,
    })
}

/// The time limit of one command: 60 s unless asked, 1 s to 30 min, within the plan's cap.
pub fn time_limit(asked_ms: Option<u64>, plan: &Plan) -> Result<Duration, SettingsError> {
    let Some(asked) = asked_ms else {
        return Ok(DEFAULT_TIME_LIMIT);
    };
    let (min, max) = TIME_LIMIT_MS;
    if asked < min || asked > max {
        return Err(SettingsError::OutOfRange {
            setting: "timeout_ms",
            asked,
            min,
            max,
        });
    }
    let cap = plan.max_time_limit_secs * 1000;
    if asked > cap {
        return Err(SettingsError::OverCap {
            setting: "timeout_ms",
            asked,
            cap,
        });
    }
    Ok(Duration::from_millis(asked))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::config::Network;

    fn plan() -> Plan {
        Plan {
            max_cpus: 4,
            max_memory_mib: 2048,
            max_disk_mib: 8192,
            max_time_limit_secs: 1800,
            max_idle_secs: 86400,
            max_age_secs: 86400,
            max_live: 10,
            max_kept: 5,
            max_kept_bytes: 10 << 30,
            network: Network::Mirrors,
            templates: vec!["minimal".into(), "python".into()],
            max_hosts: 16,
        }
    }

    fn templates() -> Templates {
        [
            ("minimal", ""),
            ("python", "apk add python3"),
            ("node", "apk add nodejs"),
        ]
        .into_iter()
        .map(|(k, v)| (k.to_string(), v.to_string()))
        .collect()
    }

    fn asked(f: impl FnOnce(&mut Requested)) -> Result<Granted, SettingsError> {
        let mut r = Requested::default();
        f(&mut r);
        grant(&r, &plan(), &templates())
    }

    #[test]
    fn defaults_are_2_cpus_512_mib_1024_mib_disk_minimal_30_min() {
        let g = asked(|_| {}).unwrap();
        assert_eq!(
            g,
            Granted {
                template: "minimal".into(),
                cpus: 2,
                memory_mib: 512,
                disk_mib: 1024,
                idle: Duration::from_secs(30 * 60),
                keep: false,
            }
        );
    }

    #[test]
    fn values_round_up_to_steps() {
        let g = asked(|r| {
            r.cpus = Some(3);
            r.memory_mib = Some(700);
            r.disk_mib = Some(1500);
        })
        .unwrap();
        assert_eq!((g.cpus, g.memory_mib, g.disk_mib), (4, 1024, 2048));
    }

    #[test]
    fn over_cap_names_the_cap() {
        let e = asked(|r| r.cpus = Some(8)).unwrap_err();
        assert_eq!(
            e,
            SettingsError::OverCap {
                setting: "cpus",
                asked: 8,
                cap: 4
            }
        );
        assert_eq!(e.to_string(), "cpus 8 is over the plan's cap of 4");
        // 1500 rounds up to 2048, past a 1024 cap: the rounded value is reported.
        let mut p = plan();
        p.max_disk_mib = 1024;
        let r = Requested {
            disk_mib: Some(1500),
            ..Default::default()
        };
        assert_eq!(
            grant(&r, &p, &templates()).unwrap_err(),
            SettingsError::OverCap {
                setting: "disk_mib",
                asked: 2048,
                cap: 1024
            }
        );
        let e = asked(|r| r.idle_minutes = Some(1441)).unwrap_err();
        assert!(matches!(e, SettingsError::OutOfRange { .. }));
        let mut p = plan();
        p.max_idle_secs = 600;
        let r = Requested {
            idle_minutes: Some(30),
            ..Default::default()
        };
        assert_eq!(
            grant(&r, &p, &templates()).unwrap_err(),
            SettingsError::OverCap {
                setting: "idle_minutes",
                asked: 30,
                cap: 10
            }
        );
    }

    #[test]
    fn a_default_over_the_cap_is_lowered_to_the_largest_step_at_or_below_it() {
        let mut p = plan();
        p.max_cpus = 1;
        p.max_memory_mib = 300;
        p.max_idle_secs = 600;
        let g = grant(&Requested::default(), &p, &templates()).unwrap();
        assert_eq!((g.cpus, g.memory_mib, g.disk_mib), (1, 256, 1024));
        assert_eq!(g.idle, Duration::from_secs(10 * 60));
        // An asked value over the cap is still refused.
        let r = Requested {
            cpus: Some(2),
            ..Default::default()
        };
        assert_eq!(
            grant(&r, &p, &templates()).unwrap_err(),
            SettingsError::OverCap {
                setting: "cpus",
                asked: 2,
                cap: 1
            }
        );
        let r = Requested {
            memory_mib: Some(512),
            ..Default::default()
        };
        let e = grant(&r, &p, &templates()).unwrap_err();
        assert_eq!(
            e.to_string(),
            "memory_mib 512 is over the plan's cap of 300"
        );
        // A cap below every step leaves nothing to lower to.
        p.max_disk_mib = 512;
        let e = grant(&Requested::default(), &p, &templates()).unwrap_err();
        assert_eq!(e.to_string(), "disk_mib 1024 is over the plan's cap of 512");
        p.max_disk_mib = 8192;
        p.max_idle_secs = 30;
        let e = grant(&Requested::default(), &p, &templates()).unwrap_err();
        assert_eq!(e.to_string(), "idle_minutes 1 is over the plan's cap of 0");
    }

    #[test]
    fn out_of_range_is_refused() {
        let range = |setting, asked, min, max| SettingsError::OutOfRange {
            setting,
            asked,
            min,
            max,
        };
        assert_eq!(
            asked(|r| r.cpus = Some(0)).unwrap_err(),
            range("cpus", 0, 1, 16)
        );
        assert_eq!(
            asked(|r| r.cpus = Some(17)).unwrap_err(),
            range("cpus", 17, 1, 16)
        );
        assert_eq!(
            asked(|r| r.memory_mib = Some(5000)).unwrap_err(),
            range("memory_mib", 5000, 256, 4096)
        );
        assert_eq!(
            asked(|r| r.disk_mib = Some(40000)).unwrap_err(),
            range("disk_mib", 40000, 1024, 32768)
        );
        assert_eq!(
            asked(|r| r.idle_minutes = Some(0)).unwrap_err(),
            range("idle_minutes", 0, 1, 1440)
        );
        assert_eq!(
            asked(|r| r.idle_minutes = Some(1441)).unwrap_err(),
            range("idle_minutes", 1441, 1, 1440)
        );
    }

    #[test]
    fn a_template_outside_the_plan_is_refused() {
        let e = asked(|r| r.template = Some("node".into())).unwrap_err();
        assert_eq!(e, SettingsError::TemplateNotInPlan("node".into()));
        assert_eq!(e.to_string(), "template node is not in the plan");
        let e = asked(|r| r.template = Some("nope".into())).unwrap_err();
        assert_eq!(e, SettingsError::UnknownTemplate("nope".into()));
        assert_eq!(e.to_string(), "unknown template nope");
        assert_eq!(
            asked(|r| r.template = Some("python".into()))
                .unwrap()
                .template,
            "python"
        );
    }

    #[test]
    fn time_limit_defaults_to_60_s_and_is_checked() {
        let p = plan();
        assert_eq!(time_limit(None, &p), Ok(Duration::from_secs(60)));
        assert_eq!(time_limit(Some(1000), &p), Ok(Duration::from_secs(1)));
        assert_eq!(
            time_limit(Some(999), &p),
            Err(SettingsError::OutOfRange {
                setting: "timeout_ms",
                asked: 999,
                min: 1000,
                max: 1_800_000
            })
        );
        assert_eq!(
            time_limit(Some(1_800_001), &p),
            Err(SettingsError::OutOfRange {
                setting: "timeout_ms",
                asked: 1_800_001,
                min: 1000,
                max: 1_800_000
            })
        );
        let mut small = plan();
        small.max_time_limit_secs = 120;
        assert_eq!(
            time_limit(Some(300_000), &small),
            Err(SettingsError::OverCap {
                setting: "timeout_ms",
                asked: 300_000,
                cap: 120_000
            })
        );
        assert_eq!(
            time_limit(Some(120_000), &small),
            Ok(Duration::from_secs(120))
        );
    }
}
