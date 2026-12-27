// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The server's config file: listen address, kernel sets, plans, accounts and how callers
//! authenticate, and for two processes the router's sandbox hosts and the internal secret. Each
//! mode has its listen rule: loopback only in one process, any address with TLS for the router,
//! any address with the secret for the sandboxes.

use std::collections::BTreeMap;
use std::fmt;
use std::net::{IpAddr, SocketAddr};
use std::path::{Path, PathBuf};

use axum::http::{HeaderValue, Uri};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

/// Template name to the text that prepares the sandbox (empty for none).
pub type Templates = BTreeMap<String, String>;

/// The process a config is read for.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Mode {
    /// The API and the sandboxes, in one process.
    OneProcess,
    /// The API; the sandboxes run on the hosts of `[router.sandboxes]`.
    Router,
    /// The sandboxes, for a router: the internal API on `[sandboxes] listen`.
    Sandboxes,
}

#[derive(Debug)]
pub enum ConfigError {
    Read(PathBuf, std::io::Error),
    Parse(String),
    ListenNotLoopback(String),
    /// A listen that is not an ip:port.
    BadListen(String),
    /// Router mode on an address that is not loopback, without TLS.
    ListenNeedsTls(String),
    /// A missing or bad `[router]` field.
    Router(String),
    /// A missing or bad `[sandboxes]` field.
    Sandboxes(String),
    /// The internal secret's file; the text never holds the secret.
    Secret(PathBuf, String),
    EmptyAccountId,
    /// An id with `:`, which would read as another environment's owner key.
    BadAccountId(String),
    DuplicateAccountId(String),
    DuplicateKeyHash {
        first: String,
        second: String,
    },
    UnknownPlan {
        account: String,
        plan: String,
    },
    BadKeyHash {
        account: String,
    },
    UnknownKernelSet(String),
    UnknownTemplate {
        plan: String,
        template: String,
    },
    /// Keys off and no token mode.
    NoAuth,
    /// A bad `[auth.tokens]` field.
    Tokens(String),
    /// The JWKS could not be loaded at start.
    Jwks(String),
    /// A bad `[auth] admin_key_sha256`.
    AdminKey(String),
}

impl fmt::Display for ConfigError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Read(p, e) => write!(f, "cannot read {}: {e}", p.display()),
            Self::Parse(e) => write!(f, "cannot parse the config: {e}"),
            Self::ListenNotLoopback(listen) => write!(
                f,
                "listen {listen} is not a loopback ip:port (127.0.0.0/8 or [::1]): the API is \
                 plain HTTP with bearer keys"
            ),
            Self::BadListen(listen) => write!(f, "listen {listen} is not an ip:port"),
            Self::ListenNeedsTls(listen) => write!(
                f,
                "listen {listen} is not loopback: router mode serves other hosts over HTTPS \
                 only, so set [router] tls_cert and tls_key"
            ),
            Self::Router(why) => write!(f, "[router]: {why}"),
            Self::Sandboxes(why) => write!(f, "[sandboxes]: {why}"),
            Self::Secret(p, why) => write!(f, "the internal secret {}: {why}", p.display()),
            Self::EmptyAccountId => write!(f, "account id \"\" is empty"),
            Self::BadAccountId(id) => write!(
                f,
                "account id \"{id}\" has a ':', which joins an account to an environment in the \
                 server's owner keys, so its sandboxes would mix with another environment's: \
                 rename the account (see \"Upgrading from 0.1.x\" in the README)"
            ),
            Self::DuplicateAccountId(id) => write!(f, "account id \"{id}\" appears twice"),
            Self::DuplicateKeyHash { first, second } => {
                write!(f, "accounts {first} and {second} have the same key_sha256")
            }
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
            Self::NoAuth => write!(
                f,
                "auth.keys = false needs [auth.tokens]: no call could pass"
            ),
            Self::Tokens(why) => write!(f, "auth.tokens: {why}"),
            Self::Jwks(why) => write!(f, "cannot load the jwks: {why}"),
            Self::AdminKey(why) => write!(f, "auth.admin_key_sha256: {why}"),
        }
    }
}

impl std::error::Error for ConfigError {}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Deserialize, Serialize)]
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
    /// Extra hosts an environment may list; a longer list is cut.
    #[serde(default = "sixteen_hosts")]
    pub max_hosts: u32,
}

fn sixteen_hosts() -> u32 {
    16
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

/// How callers authenticate: Bearer keys of `[[accounts]]`, signed tokens, or both.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AuthConfig {
    /// A deployment turns the keys off.
    pub keys: bool,
    /// None: no token mode.
    pub tokens: Option<TokensConfig>,
    /// Key mode's admin key (its SHA-256), for the admin routes; None: key mode has none.
    pub admin_key_sha256: Option<[u8; 32]>,
}

impl Default for AuthConfig {
    fn default() -> AuthConfig {
        AuthConfig {
            keys: true,
            tokens: None,
            admin_key_sha256: None,
        }
    }
}

/// The `[auth.tokens]` table.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TokensConfig {
    pub issuer: String,
    pub audience: String,
    pub jwks: JwksSource,
    /// The `sub` of the admin calls of Golem's own services.
    pub admin_subject: String,
}

/// Where the JWKS is: read at start, and again when a token names a key it does not have.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum JwksSource {
    File(PathBuf),
    /// Also fetched every 5 minutes.
    Url(String),
}

impl fmt::Display for JwksSource {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::File(p) => write!(f, "{}", p.display()),
            Self::Url(u) => f.write_str(u),
        }
    }
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct RawAuth {
    #[serde(default = "keys_on")]
    keys: bool,
    tokens: Option<RawTokens>,
    admin_key_sha256: Option<String>,
}

fn keys_on() -> bool {
    true
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct RawTokens {
    issuer: String,
    audience: String,
    jwks_file: Option<PathBuf>,
    jwks_url: Option<String>,
    #[serde(default = "registry_subject")]
    admin_subject: String,
}

fn registry_subject() -> String {
    "service:registry".to_string()
}

impl RawAuth {
    fn check(self, accounts: &[Account]) -> Result<AuthConfig, ConfigError> {
        let tokens = self.tokens.map(RawTokens::check).transpose()?;
        if !self.keys && tokens.is_none() {
            return Err(ConfigError::NoAuth);
        }
        let admin_key_sha256 = match &self.admin_key_sha256 {
            None => None,
            Some(hex) => Some(admin_key(hex, self.keys, accounts)?),
        };
        Ok(AuthConfig {
            keys: self.keys,
            tokens,
            admin_key_sha256,
        })
    }
}

/// The admin key's hash: a key mode key that no account has, so no account key opens the admin
/// routes.
fn admin_key(hex: &str, keys: bool, accounts: &[Account]) -> Result<[u8; 32], ConfigError> {
    let bad = |why: String| Err(ConfigError::AdminKey(why));
    let Some(hash) = decode_hex32(hex) else {
        return bad("must be 64 hex digits".into());
    };
    if !keys {
        return bad("needs auth.keys = true".into());
    }
    match accounts.iter().find(|a| a.key_sha256 == hash) {
        Some(a) => bad(format!("is the key of account {}", a.id)),
        None => Ok(hash),
    }
}

impl RawTokens {
    fn check(self) -> Result<TokensConfig, ConfigError> {
        let bad = |why: &str| Err(ConfigError::Tokens(why.to_string()));
        if self.issuer.is_empty() {
            return bad("issuer is empty");
        }
        if self.audience.is_empty() {
            return bad("audience is empty");
        }
        // Disjoint from the agents' `agent:<id>`, so no agent token is an admin token.
        if self.admin_subject.is_empty() || self.admin_subject.starts_with("agent:") {
            return bad("admin_subject must not start with agent:");
        }
        let jwks = match (self.jwks_file, self.jwks_url) {
            (Some(file), None) => JwksSource::File(file),
            (None, Some(url)) if https_or_loopback(&url) => JwksSource::Url(url),
            (None, Some(_)) => {
                return bad(
                    "jwks_url must be https:// or http:// to a loopback ip, with no user info",
                );
            }
            _ => return bad("give exactly one of jwks_file and jwks_url"),
        };
        Ok(TokensConfig {
            issuer: self.issuer,
            audience: self.audience,
            jwks,
            admin_subject: self.admin_subject,
        })
    }
}

/// Keys fetched over plain HTTP from another host could be anyone's. Judged on the URI as the
/// HTTP client parses it; with no user info, no `@` can put another host behind a loopback one.
fn https_or_loopback(url: &str) -> bool {
    let Ok(uri) = url.parse::<Uri>() else {
        return false;
    };
    let Some(authority) = uri.authority().filter(|a| !a.as_str().contains('@')) else {
        return false;
    };
    let host = authority.host();
    match uri.scheme_str() {
        Some("https") => !host.is_empty(),
        Some("http") => {
            let ip = host.strip_prefix('[').and_then(|h| h.strip_suffix(']'));
            ip.unwrap_or(host)
                .parse::<IpAddr>()
                .is_ok_and(|ip| ip.is_loopback())
        }
        _ => false,
    }
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct RawRouter {
    internal_secret_file: PathBuf,
    tls_cert: Option<PathBuf>,
    tls_key: Option<PathBuf>,
    #[serde(default)]
    sandboxes: BTreeMap<String, String>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct RawSandboxes {
    listen: String,
    internal_secret_file: PathBuf,
    #[serde(default = "first_uid")]
    first_uid: u32,
    #[serde(default = "uid_count")]
    uid_count: u32,
    #[serde(default = "worker_idle_secs")]
    worker_idle_secs: u64,
    #[serde(default = "confine_here")]
    confine: bool,
    #[serde(default)]
    allow_unconfined: bool,
    warm_profiles: Option<Vec<String>>,
    #[serde(default)]
    doh: Vec<String>,
}

/// Inside the 65,536 ids of a user-namespaced pod, the builder at 9999, clear of 65534.
fn first_uid() -> u32 {
    10_000
}

fn uid_count() -> u32 {
    50_000
}

fn worker_idle_secs() -> u64 {
    600
}

fn confine_here() -> bool {
    cfg!(target_os = "linux")
}

/// The `[router]` table.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RouterConfig {
    pub internal_secret_file: PathBuf,
    /// The PEM certificate chain and private key of HTTPS.
    pub tls: Option<(PathBuf, PathBuf)>,
    /// The sandbox hosts by name, each the base URL of a `sandboxes` process.
    pub sandboxes: BTreeMap<String, String>,
}

/// The `[sandboxes]` table; its `listen` is the config's `listen` in sandboxes mode.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SandboxesConfig {
    pub internal_secret_file: PathBuf,
    /// Each account's worker runs as one uid of `first_uid..first_uid + uid_count`; the
    /// builder's is `first_uid - 1`.
    pub first_uid: u32,
    pub uid_count: u32,
    /// A worker with no live sandbox and no call for this long is ended by its supervisor.
    pub worker_idle_secs: u64,
    pub confine: bool,
    pub allow_unconfined: bool,
    /// Templates whose base the supervisor builds at its start, each at the default settings
    /// with `kernel_set`; other profiles get theirs on first use. The default: every template.
    pub warm_profiles: Vec<String>,
    /// The resolvers over HTTPS of the workers' and builders' lookups, asked in order; none: the
    /// host's resolver.
    pub doh: Vec<String>,
}

impl RawSandboxes {
    fn check(self, templates: &Templates) -> Result<SandboxesConfig, ConfigError> {
        let bad = |why: &str| Err(ConfigError::Sandboxes(why.to_string()));
        // The builder's uid, first_uid - 1, is never root.
        if self.first_uid < 2 {
            return bad("first_uid must be 2 or more");
        }
        if self.uid_count == 0 || self.first_uid.checked_add(self.uid_count - 1).is_none() {
            return bad("uid_count must be 1 or more, and the range must end below 2^32");
        }
        if self.worker_idle_secs == 0 {
            return bad("worker_idle_secs must be 1 or more");
        }
        let warm = (self.warm_profiles).unwrap_or_else(|| templates.keys().cloned().collect());
        if let Some(t) = warm.iter().find(|t| !templates.contains_key(*t)) {
            return bad(&format!(
                "warm_profiles: template {t} is not in [templates]"
            ));
        }
        if let Some((url, why)) =
            (self.doh.iter()).find_map(|u| crate::doh::check_url(u).err().map(|why| (u, why)))
        {
            return bad(&format!("doh: {url}: {why}"));
        }
        Ok(SandboxesConfig {
            internal_secret_file: self.internal_secret_file,
            first_uid: self.first_uid,
            uid_count: self.uid_count,
            worker_idle_secs: self.worker_idle_secs,
            confine: self.confine,
            allow_unconfined: self.allow_unconfined,
            warm_profiles: warm,
            doh: self.doh,
        })
    }
}

impl RawRouter {
    fn check(self) -> Result<RouterConfig, ConfigError> {
        let bad = |why: String| Err(ConfigError::Router(why));
        let tls = match (self.tls_cert, self.tls_key) {
            (Some(cert), Some(key)) => Some((cert, key)),
            (None, None) => None,
            _ => return bad("set both tls_cert and tls_key, or neither".into()),
        };
        if self.sandboxes.is_empty() {
            return bad("[router.sandboxes] names no sandbox host".into());
        }
        for (name, url) in &self.sandboxes {
            if name.is_empty() {
                return bad("a sandbox host has an empty name".into());
            }
            if url
                .parse::<Uri>()
                .is_ok_and(|u| u.scheme_str() == Some("https"))
            {
                return bad(format!(
                    "the sandbox host {name} has the URL {url:?}: a sandbox host serves plain \
                     HTTP only, so use http://; a mesh with mTLS between the pods can carry the \
                     hop over TLS"
                ));
            }
            if !is_base_url(url) {
                return bad(format!(
                    "the sandbox host {name} has the URL {url:?}: use http://, a host and a \
                     port, with no user info and no path"
                ));
            }
        }
        Ok(RouterConfig {
            internal_secret_file: self.internal_secret_file,
            tls,
            sandboxes: self.sandboxes,
        })
    }
}

/// `http://host:port`, with no user info, path or query: no sandboxes listener serves TLS.
fn is_base_url(url: &str) -> bool {
    let Ok(uri) = url.parse::<Uri>() else {
        return false;
    };
    let plain = uri.path_and_query().is_none_or(|p| p.as_str() == "/");
    let authority = uri
        .authority()
        .is_some_and(|a| !a.as_str().contains('@') && !a.host().is_empty());
    uri.scheme_str() == Some("http") && authority && plain
}

/// The secret in `path`, without the whitespace around it; an empty one is refused, and so is
/// one that a header cannot carry.
pub fn read_secret(path: &Path) -> Result<String, ConfigError> {
    let text = std::fs::read_to_string(path)
        .map_err(|e| ConfigError::Secret(path.into(), format!("cannot be read: {e}")))?;
    let secret = text.trim();
    if secret.is_empty() {
        return Err(ConfigError::Secret(path.into(), "is empty".into()));
    }
    if HeaderValue::from_str(secret).is_err() {
        return Err(ConfigError::Secret(
            path.into(),
            "has a control character or DEL, which a header cannot carry".into(),
        ));
    }
    Ok(secret.to_string())
}

#[derive(Debug, Deserialize)]
struct Raw {
    listen: Option<String>,
    state_dir: PathBuf,
    kernel_set: String,
    kernel_sets: BTreeMap<String, PathBuf>,
    server: ServerLimits,
    templates: Templates,
    plans: BTreeMap<String, Plan>,
    #[serde(default)]
    accounts: Vec<RawAccount>,
    auth: Option<RawAuth>,
    router: Option<RawRouter>,
    sandboxes: Option<RawSandboxes>,
}

#[derive(Debug, Clone)]
pub struct ServerConfig {
    /// The address this process serves on: in sandboxes mode `[sandboxes] listen`.
    pub listen: String,
    pub state_dir: PathBuf,
    pub kernel_set: String,
    pub kernel_sets: BTreeMap<String, PathBuf>,
    pub server: ServerLimits,
    pub templates: Templates,
    pub plans: BTreeMap<String, Plan>,
    pub accounts: Vec<Account>,
    pub auth: AuthConfig,
    pub router: Option<RouterConfig>,
    pub sandboxes: Option<SandboxesConfig>,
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
pub(crate) fn ct_eq(a: &[u8; 32], b: &[u8; 32]) -> bool {
    let mut diff = 0u8;
    for i in 0..32 {
        diff |= a[i] ^ b[i];
    }
    diff == 0
}

/// The address `mode` serves on, by its rule.
fn listen_of(
    mode: Mode,
    listen: Option<String>,
    router: Option<&RouterConfig>,
    sandboxes: Option<&RawSandboxes>,
) -> Result<String, ConfigError> {
    let loopback = |l: &str| l.parse::<SocketAddr>().is_ok_and(|a| a.ip().is_loopback());
    match mode {
        // Plain HTTP with bearer keys.
        Mode::OneProcess => {
            let listen =
                listen.ok_or_else(|| ConfigError::Parse("missing field `listen`".into()))?;
            match loopback(&listen) {
                true => Ok(listen),
                false => Err(ConfigError::ListenNotLoopback(listen)),
            }
        }
        Mode::Router => {
            let listen =
                listen.ok_or_else(|| ConfigError::Parse("missing field `listen`".into()))?;
            let router = router.ok_or_else(|| {
                ConfigError::Router(
                    "router mode needs the table, with internal_secret_file and \
                     [router.sandboxes]"
                        .into(),
                )
            })?;
            if listen.parse::<SocketAddr>().is_err() {
                return Err(ConfigError::BadListen(listen));
            }
            match loopback(&listen) || router.tls.is_some() {
                true => Ok(listen),
                false => Err(ConfigError::ListenNeedsTls(listen)),
            }
        }
        // Any address: each call needs the internal secret.
        Mode::Sandboxes => {
            let sandboxes = sandboxes.ok_or_else(|| {
                ConfigError::Sandboxes(
                    "sandboxes mode needs the table, with listen and internal_secret_file".into(),
                )
            })?;
            match sandboxes.listen.parse::<SocketAddr>() {
                Ok(_) => Ok(sandboxes.listen.clone()),
                Err(_) => Err(ConfigError::BadListen(sandboxes.listen.clone())),
            }
        }
    }
}

impl ServerConfig {
    /// The config of one process with the API and the sandboxes.
    pub fn load(path: &Path) -> Result<ServerConfig, ConfigError> {
        Self::load_for(path, Mode::OneProcess)
    }

    pub fn load_for(path: &Path, mode: Mode) -> Result<ServerConfig, ConfigError> {
        let text = std::fs::read_to_string(path).map_err(|e| ConfigError::Read(path.into(), e))?;
        Self::parse_for(&text, mode)
    }

    /// `parse_for` one process.
    pub fn parse(text: &str) -> Result<ServerConfig, ConfigError> {
        Self::parse_for(text, Mode::OneProcess)
    }

    pub fn parse_for(text: &str, mode: Mode) -> Result<ServerConfig, ConfigError> {
        let raw: Raw = toml::from_str(text).map_err(|e| ConfigError::Parse(e.to_string()))?;
        let router = raw.router.map(RawRouter::check).transpose()?;
        let listen = listen_of(mode, raw.listen, router.as_ref(), raw.sandboxes.as_ref())?;
        let sandboxes = (raw.sandboxes)
            .map(|s| s.check(&raw.templates))
            .transpose()?;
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
            // 0.1.x took any other id; ids reach file names only hashed.
            if a.id.contains(':') {
                return Err(ConfigError::BadAccountId(a.id));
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
            // The same hash would let only one of the two accounts authenticate.
            if let Some(b) = accounts.iter().find(|b| b.key_sha256 == key_sha256) {
                return Err(ConfigError::DuplicateKeyHash {
                    first: b.id.clone(),
                    second: a.id,
                });
            }
            accounts.push(Account {
                id: a.id,
                key_sha256,
                plan: a.plan,
                hosts: a.hosts,
            });
        }
        let auth = raw
            .auth
            .map_or(Ok(AuthConfig::default()), |a| a.check(&accounts))?;
        Ok(ServerConfig {
            listen,
            state_dir: raw.state_dir,
            kernel_set: raw.kernel_set,
            kernel_sets: raw.kernel_sets,
            server: raw.server,
            templates: raw.templates,
            plans: raw.plans,
            accounts,
            auth,
            router,
            sandboxes,
        })
    }

    /// A start-up warning when the accounts' Bearer keys work beside the tokens, as the
    /// example's public keys would.
    pub fn keys_beside_tokens(&self) -> Option<String> {
        if !self.auth.keys || self.auth.tokens.is_none() || self.accounts.is_empty() {
            return None;
        }
        Some(format!(
            "wasmkernel-server: warning: auth.keys is on beside [auth.tokens], so the Bearer keys \
             of the {} [[accounts]] work beside the tokens; the keys of config.example.toml are \
             public. A deployment sets auth.keys = false",
            self.accounts.len()
        ))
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

    /// Whether `key` is key mode's admin key, compared as `account_by_key` does; never with the
    /// keys off.
    pub fn is_admin_key(&self, key: &str) -> bool {
        let Some(hash) = self.auth.admin_key_sha256.filter(|_| self.auth.keys) else {
            return false;
        };
        let digest: [u8; 32] = Sha256::digest(key.as_bytes()).into();
        ct_eq(&digest, &hash)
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
        // Not in the file: the default.
        assert_eq!(dev.max_hosts, 16);
        assert_eq!(cfg.accounts.len(), 2);
        assert_eq!(cfg.accounts[0].hosts, ["example.org"]);
        assert!(cfg.accounts[1].hosts.is_empty());
        assert!(cfg.auth.keys);
        assert_eq!(cfg.auth.tokens, None);
    }

    /// The example with its `[auth]` table replaced by `auth`.
    fn with_auth(auth: &str) -> Result<ServerConfig, ConfigError> {
        let example = include_str!("../config.example.toml");
        let at = example.find("[auth]").unwrap();
        let end = example[at..].find("[[accounts]]").unwrap() + at;
        ServerConfig::parse(&format!("{}{auth}\n{}", &example[..at], &example[end..]))
    }

    const TOKENS: &str = "[auth.tokens]\nissuer = \"golem-local\"\naudience = \"compute\"\n";

    #[test]
    fn an_account_id_that_0_1_x_took_loads() {
        let example = include_str!("../config.example.toml");
        let over = "a".repeat(65);
        for id in ["team.a", "test b", "a/b", "é", over.as_str()] {
            let text = example.replace("id = \"test-b\"", &format!("id = \"{id}\""));
            let cfg = ServerConfig::parse(&text).unwrap_or_else(|e| panic!("{id}: {e}"));
            assert_eq!(cfg.account_by_key("test-b-key").unwrap().id, id);
        }
    }

    #[test]
    fn an_account_id_with_a_colon_is_refused_by_name() {
        let example = include_str!("../config.example.toml");
        for bad in ["a:b", ":", "a:"] {
            let text = example.replace("id = \"test-b\"", &format!("id = \"{bad}\""));
            let err = ServerConfig::parse(&text).unwrap_err();
            assert!(
                matches!(&err, ConfigError::BadAccountId(id) if id == bad),
                "{bad}: {err:?}"
            );
        }
        let text = example.replace("id = \"test-b\"", "id = \"a:b\"");
        assert_eq!(
            ServerConfig::parse(&text).unwrap_err().to_string(),
            "account id \"a:b\" has a ':', which joins an account to an environment in the \
             server's owner keys, so its sandboxes would mix with another environment's: rename \
             the account (see \"Upgrading from 0.1.x\" in the README)"
        );
    }

    #[test]
    fn no_auth_table_is_key_mode() {
        let example = include_str!("../config.example.toml");
        let at = example.find("[auth]").unwrap();
        let end = example[at..].find("[[accounts]]").unwrap() + at;
        let text = format!("{}{}", &example[..at], &example[end..]);
        let cfg = ServerConfig::parse(&text).unwrap();
        assert!(cfg.auth.keys);
        assert_eq!(cfg.auth.tokens, None);
    }

    #[test]
    fn token_mode_takes_exactly_one_jwks_source() {
        let cfg = with_auth(&format!(
            "[auth]\nkeys = false\n{TOKENS}jwks_file = \"/k/jwks.json\"\n"
        ))
        .unwrap();
        assert!(!cfg.auth.keys);
        let t = cfg.auth.tokens.unwrap();
        assert_eq!(
            (t.issuer.as_str(), t.audience.as_str()),
            ("golem-local", "compute")
        );
        assert_eq!(t.jwks, JwksSource::File("/k/jwks.json".into()));
        // The spec's subject of Golem's own services when none is given.
        assert_eq!(t.admin_subject, "service:registry");

        let url = "https://golem.example/.well-known/jwks.json";
        let cfg = with_auth(&format!(
            "[auth]\n{TOKENS}jwks_url = \"{url}\"\nadmin_subject = \"service:x\"\n"
        ))
        .unwrap();
        assert!(cfg.auth.keys);
        let t = cfg.auth.tokens.unwrap();
        assert_eq!(t.jwks, JwksSource::Url(url.into()));
        assert_eq!(t.admin_subject, "service:x");

        for sources in ["", "jwks_file = \"/a\"\njwks_url = \"https://b/\"\n"] {
            let err = with_auth(&format!("[auth]\n{TOKENS}{sources}")).unwrap_err();
            assert_eq!(
                err.to_string(),
                "auth.tokens: give exactly one of jwks_file and jwks_url",
                "{sources:?}"
            );
        }
    }

    #[test]
    fn keys_off_without_tokens_is_refused() {
        let err = with_auth("[auth]\nkeys = false\n").unwrap_err();
        assert!(matches!(err, ConfigError::NoAuth), "{err:?}");
        assert_eq!(
            err.to_string(),
            "auth.keys = false needs [auth.tokens]: no call could pass"
        );
    }

    #[test]
    fn a_misspelt_auth_field_is_refused() {
        // `key = false` must not leave the keys on unnoticed.
        for auth in [
            "[auth]\nkey = false\n".to_string(),
            format!("[auth]\n{TOKENS}jwks_file = \"/a\"\nissuer2 = \"x\"\n"),
        ] {
            let err = with_auth(&auth).unwrap_err();
            assert!(
                matches!(&err, ConfigError::Parse(e) if e.contains("unknown field")),
                "{auth}: {err:?}"
            );
        }
    }

    #[test]
    fn token_fields_are_checked() {
        let plain = "auth.tokens: jwks_url must be https:// or http:// to a loopback ip, with no \
                     user info";
        let cases = [
            ("jwks_url = \"http://golem.example/jwks.json\"\n", plain),
            ("jwks_url = \"http://localhost/jwks.json\"\n", plain),
            ("jwks_url = \"http://u@127.0.0.1/jwks.json\"\n", plain),
            ("jwks_url = \"ftp://golem.example/jwks.json\"\n", plain),
            // A client connects to the host after the last `@`: evil.example here.
            (
                "jwks_url = \"http://127.0.0.1:80@evil.example/jwks.json\"\n",
                plain,
            ),
            ("jwks_url = \"http://[::1]@evil.example/\"\n", plain),
            (
                "jwks_url = \"https://user@golem.example/jwks.json\"\n",
                plain,
            ),
            (
                "jwks_url = \"https://u:p@golem.example/jwks.json\"\n",
                plain,
            ),
            ("jwks_url = \"not a url\"\n", plain),
            (
                "jwks_file = \"/a\"\nadmin_subject = \"agent:x\"\n",
                "auth.tokens: admin_subject must not start with agent:",
            ),
        ];
        for (fields, text) in cases {
            let err = with_auth(&format!("[auth]\n{TOKENS}{fields}")).unwrap_err();
            assert_eq!(err.to_string(), text, "{fields}");
        }
        let empty =
            "[auth]\n[auth.tokens]\nissuer = \"\"\naudience = \"compute\"\njwks_file = \"/a\"\n";
        assert_eq!(
            with_auth(empty).unwrap_err().to_string(),
            "auth.tokens: issuer is empty"
        );
        for loopback in [
            "http://127.0.0.1:9000/jwks.json",
            "http://[::1]/jwks.json",
            "https://golem.example:8443/jwks.json?v=1",
        ] {
            let fields = format!("jwks_url = \"{loopback}\"\n");
            let cfg = with_auth(&format!("[auth]\n{TOKENS}{fields}")).unwrap();
            assert_eq!(
                cfg.auth.tokens.unwrap().jwks,
                JwksSource::Url(loopback.into())
            );
        }
    }

    #[test]
    fn the_admin_key_is_a_hash_no_account_has() {
        let digest: [u8; 32] = Sha256::digest(b"admin-key").into();
        let hex: String = digest.iter().map(|b| format!("{b:02x}")).collect();
        let cfg = with_auth(&format!("[auth]\nadmin_key_sha256 = \"{hex}\"\n")).unwrap();
        assert_eq!(cfg.auth.admin_key_sha256, Some(digest));
        assert!(cfg.is_admin_key("admin-key"));
        for not in ["test-a-key", "admin-key ", ""] {
            assert!(!cfg.is_admin_key(not), "{not:?}");
        }
        // None given: no admin key.
        assert!(!example().is_admin_key("admin-key"));
        assert_eq!(example().auth.admin_key_sha256, None);

        let test_a = "eb400d2e8b477a0bd03cdfdf5d89b3a7f56dabd09b4b98cf721525574bc35733";
        let cases = [
            (
                format!("[auth]\nadmin_key_sha256 = \"{hex}0\"\n"),
                "auth.admin_key_sha256: must be 64 hex digits",
            ),
            (
                format!("[auth]\nadmin_key_sha256 = \"{}\"\n", test_a.to_uppercase()),
                "auth.admin_key_sha256: is the key of account test-a",
            ),
            (
                format!(
                    "[auth]\nkeys = false\nadmin_key_sha256 = \"{hex}\"\n{TOKENS}jwks_file = \"/a\"\n"
                ),
                "auth.admin_key_sha256: needs auth.keys = true",
            ),
        ];
        for (auth, text) in cases {
            let err = with_auth(&auth).unwrap_err();
            assert_eq!(err.to_string(), text, "{auth}");
        }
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

    #[test]
    fn a_repeated_key_hash_is_refused_naming_both_accounts() {
        let example = include_str!("../config.example.toml");
        let b = "e5d8fae85accded8f57f25063551f7543128d2131b04c4ad55444e624a0167f6";
        let a = "eb400d2e8b477a0bd03cdfdf5d89b3a7f56dabd09b4b98cf721525574bc35733";
        let err = ServerConfig::parse(&example.replace(b, a)).unwrap_err();
        assert!(
            matches!(&err, ConfigError::DuplicateKeyHash { first, second }
                if first == "test-a" && second == "test-b"),
            "{err:?}"
        );
        assert_eq!(
            err.to_string(),
            "accounts test-a and test-b have the same key_sha256"
        );
        // Hex case does not make another key.
        let err = ServerConfig::parse(&example.replace(b, &a.to_uppercase())).unwrap_err();
        assert!(
            matches!(err, ConfigError::DuplicateKeyHash { .. }),
            "{err:?}"
        );
    }

    const ROUTER: &str = "[router]\ninternal_secret_file = \"/run/s\"\n\
                          [router.sandboxes]\n\"sandboxes-0\" = \"http://sandboxes-0.sandboxes:7879\"\n";
    const SANDBOXES: &str =
        "[sandboxes]\nlisten = \"0.0.0.0:7879\"\ninternal_secret_file = \"/run/s\"\n";

    /// The example with its listen set to `listen` and `tables` added, read for `mode`.
    fn for_mode(mode: Mode, listen: &str, tables: &str) -> Result<ServerConfig, ConfigError> {
        let example = include_str!("../config.example.toml")
            .replace("\"127.0.0.1:7878\"", &format!("\"{listen}\""));
        ServerConfig::parse_for(&format!("{example}\n{tables}"), mode)
    }

    #[test]
    fn router_mode_takes_any_address_only_with_tls() {
        let cfg = for_mode(Mode::Router, "127.0.0.1:7878", ROUTER).unwrap();
        let router = cfg.router.unwrap();
        assert_eq!(router.internal_secret_file, Path::new("/run/s"));
        assert_eq!(router.tls, None);
        let url = "http://sandboxes-0.sandboxes:7879";
        assert_eq!(
            router.sandboxes,
            BTreeMap::from([("sandboxes-0".into(), url.into())])
        );

        let err = for_mode(Mode::Router, "0.0.0.0:7878", ROUTER).unwrap_err();
        assert!(matches!(&err, ConfigError::ListenNeedsTls(l) if l == "0.0.0.0:7878"));
        assert_eq!(
            err.to_string(),
            "listen 0.0.0.0:7878 is not loopback: router mode serves other hosts over HTTPS only, \
             so set [router] tls_cert and tls_key"
        );
        let tls = ROUTER.replace(
            "[router.sandboxes]",
            "tls_cert = \"/t/tls.crt\"\ntls_key = \"/t/tls.key\"\n[router.sandboxes]",
        );
        let cfg = for_mode(Mode::Router, "0.0.0.0:7878", &tls).unwrap();
        assert_eq!(cfg.listen, "0.0.0.0:7878");
        let pair = (PathBuf::from("/t/tls.crt"), PathBuf::from("/t/tls.key"));
        assert_eq!(cfg.router.unwrap().tls, Some(pair));
        let err = for_mode(Mode::Router, "localhost:7878", &tls).unwrap_err();
        assert!(matches!(err, ConfigError::BadListen(_)), "{err:?}");
        // One process keeps its rule, whatever the tables say.
        let err = for_mode(Mode::OneProcess, "0.0.0.0:7878", &tls).unwrap_err();
        assert!(matches!(err, ConfigError::ListenNotLoopback(_)), "{err:?}");
    }

    #[test]
    fn a_bad_router_table_is_refused_by_name() {
        let half = ROUTER.replace(
            "[router.sandboxes]",
            "tls_cert = \"/t/c\"\n[router.sandboxes]",
        );
        let none = "[router]\ninternal_secret_file = \"/run/s\"\n";
        let cases = [
            (
                "",
                "[router]: router mode needs the table, with internal_secret_file and [router.sandboxes]",
            ),
            (
                half.as_str(),
                "[router]: set both tls_cert and tls_key, or neither",
            ),
            (none, "[router]: [router.sandboxes] names no sandbox host"),
        ];
        for (tables, text) in cases {
            let err = for_mode(Mode::Router, "127.0.0.1:7878", tables).unwrap_err();
            assert_eq!(err.to_string(), text, "{tables}");
        }
        for url in [
            "ftp://h:1",
            "http://u@h:1",
            "http://h:1/path",
            "http://h:1?q",
            "h:1",
            "",
        ] {
            let tables = ROUTER.replace("http://sandboxes-0.sandboxes:7879", url);
            let err = for_mode(Mode::Router, "127.0.0.1:7878", &tables).unwrap_err();
            assert!(
                matches!(&err, ConfigError::Router(t) if t.contains("sandboxes-0")),
                "{url}: {err:?}"
            );
        }
        // No sandbox host serves TLS: an https:// one would never answer.
        let tls = ROUTER.replace("http://sandboxes-0", "https://sandboxes-0");
        let err = for_mode(Mode::Router, "127.0.0.1:7878", &tls).unwrap_err();
        assert_eq!(
            err.to_string(),
            "[router]: the sandbox host sandboxes-0 has the URL \
             \"https://sandboxes-0.sandboxes:7879\": a sandbox host serves plain HTTP only, so \
             use http://; a mesh with mTLS between the pods can carry the hop over TLS"
        );
        let typo = ROUTER.replace("internal_secret_file", "internal_secret");
        let err = for_mode(Mode::Router, "127.0.0.1:7878", &typo).unwrap_err();
        assert!(
            matches!(&err, ConfigError::Parse(e) if e.contains("unknown field")),
            "{err:?}"
        );
    }

    #[test]
    fn sandboxes_mode_serves_its_own_listen_on_any_address() {
        let example = include_str!("../config.example.toml");
        // The top-level listen is not read in this mode.
        let text = example.replace("listen = \"127.0.0.1:7878\"\n", "");
        let cfg =
            ServerConfig::parse_for(&format!("{text}\n{SANDBOXES}"), Mode::Sandboxes).unwrap();
        assert_eq!(cfg.listen, "0.0.0.0:7879");
        let secret = cfg.sandboxes.unwrap().internal_secret_file;
        assert_eq!(secret, Path::new("/run/s"));
        let err = ServerConfig::parse_for(&text, Mode::Sandboxes).unwrap_err();
        assert_eq!(
            err.to_string(),
            "[sandboxes]: sandboxes mode needs the table, with listen and internal_secret_file"
        );
        let err = ServerConfig::parse_for(&text, Mode::OneProcess).unwrap_err();
        assert!(
            matches!(&err, ConfigError::Parse(e) if e.contains("listen")),
            "{err:?}"
        );
        let bad = SANDBOXES.replace("0.0.0.0:7879", "anywhere");
        let err = ServerConfig::parse_for(&format!("{text}\n{bad}"), Mode::Sandboxes).unwrap_err();
        assert!(matches!(err, ConfigError::BadListen(_)), "{err:?}");
        let no_secret = "[sandboxes]\nlisten = \"0.0.0.0:7879\"\n";
        let err =
            ServerConfig::parse_for(&format!("{text}\n{no_secret}"), Mode::Sandboxes).unwrap_err();
        assert!(
            matches!(&err, ConfigError::Parse(e) if e.contains("internal_secret_file")),
            "{err:?}"
        );
    }

    #[test]
    fn the_sandboxes_table_has_the_worker_defaults() {
        let example = include_str!("../config.example.toml");
        let read = |extra: &str| {
            ServerConfig::parse_for(&format!("{example}\n{SANDBOXES}{extra}"), Mode::Sandboxes)
                .map(|cfg| cfg.sandboxes.unwrap())
        };
        let s = read("").unwrap();
        assert_eq!(
            (s.first_uid, s.uid_count, s.worker_idle_secs),
            (10_000, 50_000, 600)
        );
        assert_eq!(s.confine, cfg!(target_os = "linux"));
        assert!(!s.allow_unconfined);
        assert_eq!(s.warm_profiles, ["full", "minimal", "node", "python"]);
        let s = read("warm_profiles = [\"python\"]\n").unwrap();
        assert_eq!(s.warm_profiles, ["python"]);
        assert!(
            read("warm_profiles = []\n")
                .unwrap()
                .warm_profiles
                .is_empty()
        );
        let s = read(
            "first_uid = 300\nuid_count = 7\nworker_idle_secs = 3\nconfine = false\n\
             allow_unconfined = true\n",
        )
        .unwrap();
        assert_eq!((s.first_uid, s.uid_count, s.worker_idle_secs), (300, 7, 3));
        assert!(!s.confine && s.allow_unconfined);
        assert!(s.doh.is_empty());
        let urls = "doh = [\"https://1.1.1.1/dns-query\", \"https://8.8.8.8:443/dns-query\"]\n";
        let s = read(urls).unwrap();
        assert_eq!(
            s.doh,
            ["https://1.1.1.1/dns-query", "https://8.8.8.8:443/dns-query"]
        );
        for (extra, why) in [
            ("first_uid = 1\n", "first_uid must be 2 or more"),
            (
                "uid_count = 0\n",
                "uid_count must be 1 or more, and the range must end below 2^32",
            ),
            (
                "first_uid = 4294967295\nuid_count = 2\n",
                "uid_count must be 1 or more, and the range must end below 2^32",
            ),
            (
                "worker_idle_secs = 0\n",
                "worker_idle_secs must be 1 or more",
            ),
            (
                "warm_profiles = [\"minimal\", \"rust\"]\n",
                "warm_profiles: template rust is not in [templates]",
            ),
            (
                "doh = [\"https://dns.google/dns-query\"]\n",
                "doh: https://dns.google/dns-query: its host is not an IPv4 address; a name would \
                 need DNS to reach the resolver",
            ),
            (
                "doh = [\"https://1.1.1.1/dns-query\", \"http://8.8.8.8/dns-query\"]\n",
                "doh: http://8.8.8.8/dns-query: not https",
            ),
            (
                "doh = [\"https://1.1.1.1:8443/dns-query\"]\n",
                "doh: https://1.1.1.1:8443/dns-query: port 8443 is not 443: a confined worker \
                 may connect to ports 80 and 443 only",
            ),
        ] {
            let err = read(extra).unwrap_err();
            assert_eq!(err.to_string(), format!("[sandboxes]: {why}"), "{extra}");
        }
    }

    #[test]
    fn the_secret_file_is_read_without_its_whitespace_and_never_shown() {
        let dir = std::env::temp_dir().join(format!("wks-secret-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let file = dir.join("secret");
        std::fs::write(&file, "s3cret-value\n").unwrap();
        assert_eq!(read_secret(&file).unwrap(), "s3cret-value");
        std::fs::write(&file, " \n").unwrap();
        let err = read_secret(&file).unwrap_err();
        assert_eq!(
            err.to_string(),
            format!("the internal secret {}: is empty", file.display())
        );
        let err = read_secret(&dir.join("none")).unwrap_err();
        assert!(err.to_string().contains("cannot be read"), "{err}");
        // Refused at start: a header could not carry it, and every call would read as unanswered.
        for bad in ["s3cret\u{7f}value", "s3c\u{1}ret"] {
            std::fs::write(&file, bad).unwrap();
            let err = read_secret(&file).unwrap_err();
            assert_eq!(
                err.to_string(),
                format!(
                    "the internal secret {}: has a control character or DEL, which a header \
                     cannot carry",
                    file.display()
                )
            );
        }
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn keys_beside_tokens_give_a_start_up_warning() {
        let tokens = format!("[auth]\n{TOKENS}jwks_file = \"/k/jwks.json\"\n");
        let warning = with_auth(&tokens).unwrap().keys_beside_tokens().unwrap();
        assert!(warning.contains("the 2 [[accounts]]"), "{warning}");
        assert!(warning.contains("public"), "{warning}");
        // Keys alone, or tokens alone: no warning.
        assert_eq!(example().keys_beside_tokens(), None);
        let off = format!("[auth]\nkeys = false\n{TOKENS}jwks_file = \"/k/jwks.json\"\n");
        assert_eq!(with_auth(&off).unwrap().keys_beside_tokens(), None);
    }

    #[test]
    fn listen_must_be_a_loopback_address() {
        let example = include_str!("../config.example.toml");
        let with = |listen: &str| {
            let text = example.replace("\"127.0.0.1:7878\"", &format!("\"{listen}\""));
            ServerConfig::parse(&text)
        };
        for ok in ["127.0.0.1:7878", "127.0.0.2:0", "[::1]:7878"] {
            assert_eq!(with(ok).unwrap().listen, ok);
        }
        for bad in [
            "0.0.0.0:7878",
            "192.168.1.5:7878",
            "[::]:7878",
            "localhost:7878",
            "7878",
        ] {
            let err = with(bad).unwrap_err();
            assert!(
                matches!(&err, ConfigError::ListenNotLoopback(l) if l == bad),
                "{err:?}"
            );
        }
        assert_eq!(
            with("0.0.0.0:7878").unwrap_err().to_string(),
            "listen 0.0.0.0:7878 is not a loopback ip:port (127.0.0.0/8 or [::1]): the API is \
             plain HTTP with bearer keys"
        );
    }
}
