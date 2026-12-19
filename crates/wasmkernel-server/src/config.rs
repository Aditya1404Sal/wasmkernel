// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The server's config file: listen address, kernel sets, plans and accounts.

use std::collections::BTreeMap;
use std::fmt;
use std::path::{Path, PathBuf};

use serde::Deserialize;
use sha2::{Digest, Sha256};

/// Template name to the text that prepares the sandbox (empty for none).
pub type Templates = BTreeMap<String, String>;

#[derive(Debug)]
pub enum ConfigError {
    Read(PathBuf, std::io::Error),
    Parse(String),
    EmptyAccountId,
    DuplicateAccountId(String),
    UnknownPlan { account: String, plan: String },
    BadKeyHash { account: String },
    UnknownKernelSet(String),
    UnknownTemplate { plan: String, template: String },
}

impl fmt::Display for ConfigError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Read(p, e) => write!(f, "cannot read {}: {e}", p.display()),
            Self::Parse(e) => write!(f, "cannot parse the config: {e}"),
            Self::EmptyAccountId => write!(f, "account id \"\" is empty"),
            Self::DuplicateAccountId(id) => write!(f, "account id \"{id}\" appears twice"),
            Self::UnknownPlan { account, plan } => {
                write!(f, "account {account} names the unknown plan {plan}")
            }
            Self::BadKeyHash { account } => {
                write!(f, "account {account}: key_sha256 must be 64 hex digits")
            }
            Self::UnknownKernelSet(s) => write!(f, "kernel_set {s} is not in [kernel_sets]"),
            Self::UnknownTemplate { plan, template } => {
                write!(f, "plan {plan} names the unknown template {template}")
            }
        }
    }
}

impl std::error::Error for ConfigError {}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Network {
    Mirrors,
    Open,
}

/// Totals promised across all accounts.
#[derive(Debug, Clone, Deserialize)]
pub struct ServerLimits {
    pub max_cpus: u32,
    pub max_memory_mib: u64,
    pub max_disk_mib: u64,
}

#[derive(Debug, Clone, Deserialize)]
pub struct Plan {
    pub max_cpus: u32,
    pub max_memory_mib: u64,
    pub max_disk_mib: u32,
    pub max_time_limit_secs: u64,
    pub max_idle_secs: u64,
    pub max_age_secs: u64,
    pub max_live: u32,
    pub max_kept: u32,
    pub max_kept_bytes: u64,
    pub network: Network,
    pub templates: Vec<String>,
}

#[derive(Debug, Clone, Deserialize)]
struct RawAccount {
    id: String,
    key_sha256: String,
    plan: String,
    #[serde(default)]
    hosts: Vec<String>,
}

#[derive(Debug, Clone)]
pub struct Account {
    pub id: String,
    key_sha256: [u8; 32],
    pub plan: String,
    pub hosts: Vec<String>,
}

#[derive(Debug, Deserialize)]
struct Raw {
    listen: String,
    state_dir: PathBuf,
    kernel_set: String,
    kernel_sets: BTreeMap<String, PathBuf>,
    server: ServerLimits,
    templates: Templates,
    plans: BTreeMap<String, Plan>,
    #[serde(default)]
    accounts: Vec<RawAccount>,
}

#[derive(Debug, Clone)]
pub struct ServerConfig {
    pub listen: String,
    pub state_dir: PathBuf,
    pub kernel_set: String,
    pub kernel_sets: BTreeMap<String, PathBuf>,
    pub server: ServerLimits,
    pub templates: Templates,
    pub plans: BTreeMap<String, Plan>,
    pub accounts: Vec<Account>,
}

fn decode_hex32(s: &str) -> Option<[u8; 32]> {
    let b = s.as_bytes();
    if b.len() != 64 {
        return None;
    }
    let mut out = [0u8; 32];
    for (i, pair) in b.chunks(2).enumerate() {
        let hi = (pair[0] as char).to_digit(16)?;
        let lo = (pair[1] as char).to_digit(16)?;
        out[i] = (hi * 16 + lo) as u8;
    }
    Some(out)
}

/// Compares two digests in time that does not depend on where they differ.
fn ct_eq(a: &[u8; 32], b: &[u8; 32]) -> bool {
    let mut diff = 0u8;
    for i in 0..32 {
        diff |= a[i] ^ b[i];
    }
    diff == 0
}

impl ServerConfig {
    pub fn load(path: &Path) -> Result<ServerConfig, ConfigError> {
        let text = std::fs::read_to_string(path).map_err(|e| ConfigError::Read(path.into(), e))?;
        Self::parse(&text)
    }

    pub fn parse(text: &str) -> Result<ServerConfig, ConfigError> {
        let raw: Raw = toml::from_str(text).map_err(|e| ConfigError::Parse(e.to_string()))?;
        if !raw.kernel_sets.contains_key(&raw.kernel_set) {
            return Err(ConfigError::UnknownKernelSet(raw.kernel_set));
        }
        for (name, plan) in &raw.plans {
            if let Some(t) = plan
                .templates
                .iter()
                .find(|t| !raw.templates.contains_key(*t))
            {
                return Err(ConfigError::UnknownTemplate {
                    plan: name.clone(),
                    template: t.clone(),
                });
            }
        }
        let mut accounts = Vec::new();
        for a in raw.accounts {
            if a.id.is_empty() {
                return Err(ConfigError::EmptyAccountId);
            }
            if accounts.iter().any(|b: &Account| b.id == a.id) {
                return Err(ConfigError::DuplicateAccountId(a.id));
            }
            if !raw.plans.contains_key(&a.plan) {
                return Err(ConfigError::UnknownPlan {
                    account: a.id,
                    plan: a.plan,
                });
            }
            let Some(key_sha256) = decode_hex32(&a.key_sha256) else {
                return Err(ConfigError::BadKeyHash { account: a.id });
            };
            accounts.push(Account {
                id: a.id,
                key_sha256,
                plan: a.plan,
                hosts: a.hosts,
            });
        }
        Ok(ServerConfig {
            listen: raw.listen,
            state_dir: raw.state_dir,
            kernel_set: raw.kernel_set,
            kernel_sets: raw.kernel_sets,
            server: raw.server,
            templates: raw.templates,
            plans: raw.plans,
            accounts,
        })
    }

    /// The account whose key hashes to the stored digest; every account is compared.
    pub fn account_by_key(&self, key: &str) -> Option<&Account> {
        let digest: [u8; 32] = Sha256::digest(key.as_bytes()).into();
        let mut found = None;
        for a in &self.accounts {
            if ct_eq(&digest, &a.key_sha256) {
                found = Some(a);
            }
        }
        found
    }

    pub fn plan_of(&self, account: &Account) -> Option<&Plan> {
        self.plans.get(&account.plan)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn example() -> ServerConfig {
        ServerConfig::load(Path::new(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/config.example.toml"
        )))
        .unwrap()
    }

    #[test]
    fn the_example_config_loads() {
        let cfg = example();
        assert_eq!(cfg.listen, "127.0.0.1:7878");
        assert_eq!(cfg.kernel_set, "d972500+d7.1");
        assert_eq!(cfg.templates.len(), 4);
        assert_eq!(cfg.templates["minimal"], "");
        let dev = &cfg.plans["dev"];
        assert_eq!(dev.max_cpus, 4);
        assert_eq!(dev.network, Network::Mirrors);
        assert_eq!(dev.templates, ["minimal", "python", "node", "full"]);
        assert_eq!(cfg.accounts.len(), 2);
        assert_eq!(cfg.accounts[0].hosts, ["example.org"]);
        assert!(cfg.accounts[1].hosts.is_empty());
    }

    #[test]
    fn a_key_finds_its_account_and_a_wrong_key_none() {
        let cfg = example();
        assert_eq!(cfg.account_by_key("test-a-key").unwrap().id, "test-a");
        assert_eq!(cfg.account_by_key("test-b-key").unwrap().id, "test-b");
        assert!(cfg.account_by_key("wrong").is_none());
        assert!(cfg.account_by_key("").is_none());
    }

    #[test]
    fn an_empty_account_id_is_refused() {
        let text = include_str!("../config.example.toml").replace("id = \"test-b\"", "id = \"\"");
        let err = ServerConfig::parse(&text).unwrap_err();
        assert!(matches!(err, ConfigError::EmptyAccountId));
        assert_eq!(err.to_string(), "account id \"\" is empty");
    }

    #[test]
    fn a_repeated_account_id_is_refused() {
        let text =
            include_str!("../config.example.toml").replace("id = \"test-b\"", "id = \"test-a\"");
        let err = ServerConfig::parse(&text).unwrap_err();
        assert!(matches!(&err, ConfigError::DuplicateAccountId(id) if id == "test-a"));
        assert_eq!(err.to_string(), "account id \"test-a\" appears twice");
    }
}
