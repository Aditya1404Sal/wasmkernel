// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The caller of a request: an account, one of its environments, and what its plan grants. A
//! sandbox belongs to an (account, environment) pair; key mode's callers are in `default`.

use crate::config::{Account, Network, ServerConfig};
use crate::service::ServiceError;

/// Key mode's environment.
pub const DEFAULT_ENVIRONMENT: &str = "default";
/// The longest account or environment id.
const MAX_ID_LEN: usize = 64;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Caller {
    pub account: String,
    pub environment: String,
    /// The plan's id in the config.
    pub plan: String,
    pub network: Network,
    /// Hosts the sandboxes may reach besides the mirrors.
    pub hosts: Vec<String>,
}

impl Caller {
    /// A key-mode account's caller: environment `default`, its plan's network and its hosts.
    pub fn from_account(a: &Account, cfg: &ServerConfig) -> Caller {
        Caller {
            account: a.id.clone(),
            environment: DEFAULT_ENVIRONMENT.to_string(),
            plan: a.plan.clone(),
            network: cfg.plan_of(a).map_or(Network::Mirrors, |p| p.network),
            hosts: a.hosts.clone(),
        }
    }

    /// The save key of the caller's owners, the scope of its idempotency keys and the owner the
    /// network policy is asked about.
    pub fn owner_key(&self) -> String {
        owner_key(&self.account, &self.environment)
    }
}

/// The account id alone for `default`, so sandboxes kept before environments keep their saved
/// states (the library names a save folder by a hash of this key); else `{account}:{environment}`.
pub fn owner_key(account: &str, environment: &str) -> String {
    match environment {
        DEFAULT_ENVIRONMENT => account.to_string(),
        _ => format!("{account}:{environment}"),
    }
}

/// The (account, environment) an owner key was made of.
pub fn split_owner_key(owner_key: &str) -> (&str, &str) {
    owner_key
        .split_once(':')
        .unwrap_or((owner_key, DEFAULT_ENVIRONMENT))
}

/// An account or environment id: 1 to 64 of `A-Z a-z 0-9 _ -`, so a UUID passes and no id holds
/// the `:` of an owner key.
pub fn check_id(what: &'static str, id: &str) -> Result<(), ServiceError> {
    let ok = (1..=MAX_ID_LEN).contains(&id.len())
        && id
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-');
    if ok {
        return Ok(());
    }
    Err(ServiceError::BadName(format!(
        "bad {what} {id:?}: use 1 to 64 of A-Z a-z 0-9 _ -"
    )))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn example() -> ServerConfig {
        ServerConfig::parse(include_str!("../config.example.toml")).unwrap()
    }

    #[test]
    fn owner_key_of_default_is_the_account() {
        let cfg = example();
        let a = Caller::from_account(&cfg.accounts[0], &cfg);
        assert_eq!(
            a,
            Caller {
                account: "test-a".into(),
                environment: "default".into(),
                plan: "dev".into(),
                network: Network::Mirrors,
                hosts: vec!["example.org".into()],
            }
        );
        assert_eq!(DEFAULT_ENVIRONMENT, "default");
        // Pinned: the save folder of every sandbox kept before environments depends on it.
        assert_eq!(a.owner_key(), "test-a");
        assert_eq!(owner_key("test-b", DEFAULT_ENVIRONMENT), "test-b");
    }

    #[test]
    fn owner_key_of_another_environment_has_a_colon() {
        let cfg = example();
        let x = Caller {
            environment: "x".into(),
            ..Caller::from_account(&cfg.accounts[0], &cfg)
        };
        assert_eq!(x.owner_key(), "test-a:x");
        let uuid = "0f8fad5b-d9cb-469f-a165-70867728950e";
        assert_eq!(owner_key("test-a", uuid), format!("test-a:{uuid}"));
        // Read back, also for `default`.
        assert_eq!(split_owner_key("test-a:x"), ("test-a", "x"));
        assert_eq!(split_owner_key("test-a"), ("test-a", "default"));
    }

    #[test]
    fn ids_with_a_colon_or_over_64_bytes_are_refused() {
        let uuid = "0f8fad5b-d9cb-469f-a165-70867728950e";
        let longest = "a".repeat(64);
        for ok in ["test-a", "x", "A_b-9", uuid, longest.as_str()] {
            assert_eq!(check_id("environment", ok), Ok(()), "{ok}");
        }
        let over = "a".repeat(65);
        for bad in ["", "a:b", ":", over.as_str(), "a b", "a/b", "a.b", "é"] {
            let e = check_id("environment", bad).unwrap_err();
            assert!(
                matches!(&e, ServiceError::BadName(t) if t.starts_with("bad environment ")),
                "{bad}: {e:?}"
            );
        }
        let e = check_id("account", "a:b").unwrap_err();
        assert_eq!(
            e.to_string(),
            "bad account \"a:b\": use 1 to 64 of A-Z a-z 0-9 _ -"
        );
    }
}
