// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Signed tokens, one per call: an EdDSA (Ed25519) JWT whose header's `kid` names a key of the
//! JWKS. `verify` checks the form, the algorithm, the signature, the issuer, the audience and the
//! times; `sandbox_caller` and `verify_admin` then check who the token stands for.

use std::fmt;
use std::time::{SystemTime, UNIX_EPOCH};

use ring::signature::{ED25519, UnparsedPublicKey};
use serde::Deserialize;
use serde::de::{DeserializeOwned, IgnoredAny};

use crate::b64;
use crate::caller::{Caller, DEFAULT_ENVIRONMENT, check_id};
use crate::config::{ConfigError, Network, ServerConfig, TokensConfig};
use crate::jwks::Jwks;

/// The clock skew allowed on `exp`, `iat` and `nbf`.
pub const SKEW_SECS: u64 = 60;
/// The longest `exp - iat`: Golem's tokens live 5 minutes.
pub const MAX_LIFETIME_SECS: u64 = 300;
/// The `tool` claim of a sandbox call.
pub const COMPUTE_TOOL: &str = "compute";
/// A token is its claims and a list of hosts; a larger one is refused before any parse.
pub const MAX_TOKEN_BYTES: usize = 64 << 10;
const AGENT_PREFIX: &str = "agent:";
const ACCOUNT_RULE: &str = "its account is not 1 to 64 of A-Z a-z 0-9 _ -";
const ENVIRONMENT_RULE: &str = "its environment is not 1 to 64 of A-Z a-z 0-9 _ -";

/// A verified token's claims (`iss` and `aud` are checked, not kept).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Claims {
    pub sub: String,
    pub account: String,
    pub environment: String,
    pub agent_type: Option<String>,
    pub tool: Option<String>,
    pub plan: Option<String>,
    pub network: Option<Network>,
    pub hosts: Vec<String>,
    pub iat: u64,
    pub exp: u64,
    pub jti: Option<String>,
}

/// Why a token is refused: each is 401 `unauthorized` with its `Display` text.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TokenError {
    /// Which part is bad; it never holds a byte of the token.
    Malformed(&'static str),
    WrongAlgorithm,
    UnknownKey,
    BadSignature,
    WrongIssuer,
    WrongAudience,
    Expired,
    NotYetValid,
    TooLong,
    WrongTool,
    UnknownPlan,
    WrongSubject,
    /// Key mode's environment: its owner key is the account id alone.
    ReservedEnvironment,
}

impl fmt::Display for TokenError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Malformed(why) => write!(f, "the token is malformed: {why}"),
            Self::WrongAlgorithm => f.write_str("the token's algorithm is not EdDSA"),
            Self::UnknownKey => f.write_str("the token's key id is not in the jwks"),
            Self::BadSignature => f.write_str("the token's signature does not verify"),
            Self::WrongIssuer => f.write_str("the token's issuer is not the one configured"),
            Self::WrongAudience => f.write_str("the token's audience is not the one configured"),
            Self::Expired => f.write_str("the token expired"),
            Self::NotYetValid => f.write_str("the token is not valid yet"),
            Self::TooLong => write!(f, "the token lives over {MAX_LIFETIME_SECS} s"),
            Self::WrongTool => write!(f, "the token's tool is not {COMPUTE_TOOL}"),
            Self::UnknownPlan => f.write_str("the token's plan is not in the config"),
            Self::WrongSubject => f.write_str("the token's subject may not make this call"),
            Self::ReservedEnvironment => write!(
                f,
                "the token's environment {DEFAULT_ENVIRONMENT} is reserved for key mode"
            ),
        }
    }
}

impl std::error::Error for TokenError {}

#[derive(Deserialize)]
struct Header {
    alg: String,
    kid: Option<String>,
    /// No extension is understood, so a token that needs one is refused.
    crit: Option<IgnoredAny>,
}

#[derive(Deserialize)]
#[serde(untagged)]
enum Audience {
    One(String),
    Many(Vec<String>),
}

/// The claims as signed. A field given twice fails the parse, so no claim has two values.
#[derive(Deserialize)]
struct Payload {
    iss: Option<String>,
    aud: Option<Audience>,
    sub: String,
    #[serde(default)]
    account: String,
    #[serde(default)]
    environment: String,
    agent_type: Option<String>,
    tool: Option<String>,
    plan: Option<String>,
    network: Option<Network>,
    #[serde(default)]
    hosts: Vec<String>,
    iat: u64,
    exp: u64,
    nbf: Option<u64>,
    jti: Option<String>,
}

pub struct TokenVerifier {
    issuer: String,
    audience: String,
    admin_subject: String,
    jwks: Jwks,
}

/// A part of the token: base64url of a JSON value of type `T`, and nothing after it.
fn json_part<T: DeserializeOwned>(part: &str) -> Option<T> {
    serde_json::from_slice(&b64::decode_url(part)?).ok()
}

impl TokenVerifier {
    /// Loads the JWKS: a file or URL that gives no Ed25519 key fails the start.
    pub fn new(cfg: &TokensConfig) -> Result<TokenVerifier, ConfigError> {
        Ok(TokenVerifier {
            issuer: cfg.issuer.clone(),
            audience: cfg.audience.clone(),
            admin_subject: cfg.admin_subject.clone(),
            jwks: Jwks::load(&cfg.jwks).map_err(ConfigError::Jwks)?,
        })
    }

    /// The claims of a token whose signature, issuer, audience and times check at `now`. The
    /// signature is checked before the claims are read.
    pub fn verify(&self, token: &str, now: SystemTime) -> Result<Claims, TokenError> {
        use TokenError as E;
        if token.len() > MAX_TOKEN_BYTES {
            return Err(E::Malformed("it is over 64 KiB"));
        }
        let mut parts = token.split('.');
        let (Some(head), Some(body), Some(sig), None) =
            (parts.next(), parts.next(), parts.next(), parts.next())
        else {
            return Err(E::Malformed("it is not three parts"));
        };
        let header: Header =
            json_part(head).ok_or(E::Malformed("its header is not base64url of a JWS header"))?;
        if header.alg != "EdDSA" {
            return Err(E::WrongAlgorithm);
        }
        if header.crit.is_some() {
            return Err(E::Malformed("it has a crit header"));
        }
        let key = header
            .kid
            .and_then(|kid| self.jwks.key(&kid))
            .ok_or(E::UnknownKey)?;
        let sig = b64::decode_url(sig).ok_or(E::Malformed("its signature is not base64url"))?;
        let signed = &token[..head.len() + 1 + body.len()];
        UnparsedPublicKey::new(&ED25519, key)
            .verify(signed.as_bytes(), &sig)
            .map_err(|_| E::BadSignature)?;
        let c: Payload =
            json_part(body).ok_or(E::Malformed("its claims are not base64url of the claims"))?;
        if c.iss.as_deref() != Some(self.issuer.as_str()) {
            return Err(E::WrongIssuer);
        }
        let audience = match &c.aud {
            Some(Audience::One(aud)) => *aud == self.audience,
            Some(Audience::Many(all)) => all.contains(&self.audience),
            None => false,
        };
        if !audience {
            return Err(E::WrongAudience);
        }
        if c.exp < c.iat {
            return Err(E::Malformed("its exp is before its iat"));
        }
        if c.exp - c.iat > MAX_LIFETIME_SECS {
            return Err(E::TooLong);
        }
        let now = now.duration_since(UNIX_EPOCH).map_or(0, |d| d.as_secs());
        if now > c.exp.saturating_add(SKEW_SECS) {
            return Err(E::Expired);
        }
        let ahead = now.saturating_add(SKEW_SECS);
        if c.iat > ahead || c.nbf.is_some_and(|nbf| nbf > ahead) {
            return Err(E::NotYetValid);
        }
        Ok(Claims {
            sub: c.sub,
            account: c.account,
            environment: c.environment,
            agent_type: c.agent_type,
            tool: c.tool,
            plan: c.plan,
            network: c.network,
            hosts: c.hosts,
            iat: c.iat,
            exp: c.exp,
            jti: c.jti,
        })
    }

    /// The caller of a sandbox call: an agent's token for the compute tool, with a plan the
    /// config has and ids `check_id` takes. Its network is the claim's, `mirrors` without one.
    pub fn sandbox_caller(
        &self,
        token: &str,
        now: SystemTime,
        cfg: &ServerConfig,
    ) -> Result<Caller, TokenError> {
        let c = self.verify(token, now)?;
        if !c
            .sub
            .strip_prefix(AGENT_PREFIX)
            .is_some_and(|id| !id.is_empty())
        {
            return Err(TokenError::WrongSubject);
        }
        if c.tool.as_deref() != Some(COMPUTE_TOOL) {
            return Err(TokenError::WrongTool);
        }
        let plan = c
            .plan
            .filter(|p| cfg.plans.contains_key(p))
            .ok_or(TokenError::UnknownPlan)?;
        if check_id("account", &c.account).is_err() {
            return Err(TokenError::Malformed(ACCOUNT_RULE));
        }
        if check_id("environment", &c.environment).is_err() {
            return Err(TokenError::Malformed(ENVIRONMENT_RULE));
        }
        // Key mode's: its owner key is the account id alone, a key-mode account's sandboxes.
        if c.environment == DEFAULT_ENVIRONMENT {
            return Err(TokenError::ReservedEnvironment);
        }
        Ok(Caller {
            account: c.account,
            environment: c.environment,
            plan,
            network: c.network.unwrap_or(Network::Mirrors),
            hosts: c.hosts,
        })
    }

    /// The claims of a token of Golem's own services: `sub` is the configured admin subject, and
    /// `account` an id `check_id` takes.
    pub fn verify_admin(&self, token: &str, now: SystemTime) -> Result<Claims, TokenError> {
        let c = self.verify(token, now)?;
        if c.sub != self.admin_subject {
            return Err(TokenError::WrongSubject);
        }
        if check_id("account", &c.account).is_err() {
            return Err(TokenError::Malformed(ACCOUNT_RULE));
        }
        Ok(c)
    }

    /// The JWKS reloads since the start, for tests.
    #[doc(hidden)]
    pub fn reloads(&self) -> u64 {
        self.jwks.reloads()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::config::JwksSource;
    use crate::testsigner::{Signer, TokenSpec};
    use serde_json::{Value, json};
    use std::path::{Path, PathBuf};
    use std::time::Duration;

    const NOW: u64 = 1_766_000_000;

    struct Tmp(PathBuf);

    impl Drop for Tmp {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    /// A verifier of a new signer's JWKS, kept in a folder of its own.
    fn verifier(tag: &str) -> (TokenVerifier, Signer, Tmp) {
        let dir = std::env::temp_dir().join(format!("wks-token-unit-{}-{tag}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let signer = Signer::generate();
        signer.save(&dir).unwrap();
        let cfg = TokensConfig {
            issuer: "golem-local".into(),
            audience: "compute".into(),
            jwks: JwksSource::File(dir.join("jwks.json")),
            admin_subject: "service:registry".into(),
        };
        (TokenVerifier::new(&cfg).unwrap(), signer, Tmp(dir))
    }

    fn at(secs: u64) -> SystemTime {
        UNIX_EPOCH + Duration::from_secs(secs)
    }

    /// A good token's claims at `NOW`.
    fn spec() -> TokenSpec {
        TokenSpec {
            environment: "x".into(),
            iat: NOW,
            exp: NOW + 300,
            ..Default::default()
        }
    }

    fn example() -> ServerConfig {
        let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("config.example.toml");
        ServerConfig::load(&path).unwrap()
    }

    /// The header and claims of `spec()` as JSON, to sign changed.
    fn parts(s: &Signer) -> (Value, Value) {
        let token = s.token(&spec());
        let mut it = token.split('.');
        let mut part = || -> Value {
            serde_json::from_slice(&b64::decode_url(it.next().unwrap()).unwrap()).unwrap()
        };
        (part(), part())
    }

    fn signed(s: &Signer, header: &Value, claims: &Value) -> String {
        s.sign_raw(header.to_string().as_bytes(), claims.to_string().as_bytes())
    }

    #[test]
    fn a_good_token_gives_its_claims() {
        let (v, s, _t) = verifier("good");
        let token = s.token(&TokenSpec {
            agent_type: Some("coder".into()),
            network: Some(Network::Open),
            hosts: vec!["api.example.com".into()],
            jti: Some("j-1".into()),
            ..spec()
        });
        let c = v.verify(&token, at(NOW)).unwrap();
        assert_eq!(
            c,
            Claims {
                sub: "agent:test".into(),
                account: "test-a".into(),
                environment: "x".into(),
                agent_type: Some("coder".into()),
                tool: Some("compute".into()),
                plan: Some("dev".into()),
                network: Some(Network::Open),
                hosts: vec!["api.example.com".into()],
                iat: NOW,
                exp: NOW + 300,
                jti: Some("j-1".into()),
            }
        );
        assert_eq!(v.reloads(), 0);
    }

    #[test]
    fn the_audience_may_be_an_array_that_holds_it() {
        let (v, s, _t) = verifier("aud");
        let (header, mut claims) = parts(&s);
        claims["aud"] = json!(["storage", "compute"]);
        assert!(v.verify(&signed(&s, &header, &claims), at(NOW)).is_ok());
        for (aud, e) in [
            (json!(["storage"]), TokenError::WrongAudience),
            (json!("Compute"), TokenError::WrongAudience),
            (json!([]), TokenError::WrongAudience),
            (Value::Null, TokenError::WrongAudience),
        ] {
            claims["aud"] = aud.clone();
            let got = v.verify(&signed(&s, &header, &claims), at(NOW));
            assert_eq!(got, Err(e), "{aud}");
        }
        claims.as_object_mut().unwrap().remove("aud");
        let got = v.verify(&signed(&s, &header, &claims), at(NOW));
        assert_eq!(got, Err(TokenError::WrongAudience));
        claims["aud"] = json!(7);
        let got = v.verify(&signed(&s, &header, &claims), at(NOW));
        assert!(matches!(got, Err(TokenError::Malformed(_))), "{got:?}");
        let (_, mut claims) = parts(&s);
        claims.as_object_mut().unwrap().remove("iss");
        let got = v.verify(&signed(&s, &header, &claims), at(NOW));
        assert_eq!(got, Err(TokenError::WrongIssuer));
    }

    #[test]
    fn only_eddsa_passes_even_with_a_good_ed25519_signature() {
        let (v, s, _t) = verifier("alg");
        for alg in ["none", "HS256", "eddsa", "ES256", "Ed25519", ""] {
            let token = s.token(&TokenSpec {
                alg: Some(alg.into()),
                ..spec()
            });
            assert_eq!(
                v.verify(&token, at(NOW)),
                Err(TokenError::WrongAlgorithm),
                "{alg}"
            );
        }
        // `none` with no signature, and HS256 keyed with the public key (the confusion attack).
        let (mut header, claims) = parts(&s);
        header["alg"] = json!("none");
        let unsigned = format!(
            "{}.{}.",
            b64::encode_url(header.to_string().as_bytes()),
            b64::encode_url(claims.to_string().as_bytes())
        );
        assert_eq!(
            v.verify(&unsigned, at(NOW)),
            Err(TokenError::WrongAlgorithm)
        );
        header["alg"] = json!("HS256");
        let input = format!(
            "{}.{}",
            b64::encode_url(header.to_string().as_bytes()),
            b64::encode_url(claims.to_string().as_bytes())
        );
        let key = ring::hmac::Key::new(ring::hmac::HMAC_SHA256, &s.public_key());
        let mac = ring::hmac::sign(&key, input.as_bytes());
        let hs256 = format!("{input}.{}", b64::encode_url(mac.as_ref()));
        assert_eq!(v.verify(&hs256, at(NOW)), Err(TokenError::WrongAlgorithm));
        header.as_object_mut().unwrap().remove("alg");
        let got = v.verify(&signed(&s, &header, &claims), at(NOW));
        assert!(matches!(got, Err(TokenError::Malformed(_))), "{got:?}");
    }

    #[test]
    fn a_kid_the_jwks_lacks_is_an_unknown_key() {
        let (v, s, _t) = verifier("kid");
        let (mut header, claims) = parts(&s);
        header.as_object_mut().unwrap().remove("kid");
        let got = v.verify(&signed(&s, &header, &claims), at(NOW));
        assert_eq!(got, Err(TokenError::UnknownKey));
        // No kid looks nothing up, so it makes no reload.
        assert_eq!(v.reloads(), 0);
        let other = Signer::generate();
        assert_eq!(
            v.verify(&other.token(&spec()), at(NOW)),
            Err(TokenError::UnknownKey)
        );
        assert_eq!(v.reloads(), 1);
        // Another key under this signer's kid: its signature fails.
        let forged = other.token(&TokenSpec {
            kid: Some(s.kid()),
            ..spec()
        });
        assert_eq!(v.verify(&forged, at(NOW)), Err(TokenError::BadSignature));
    }

    #[test]
    fn bad_shapes_are_malformed() {
        let (v, s, _t) = verifier("shape");
        let good = s.token(&spec());
        let (head, rest) = good.split_once('.').unwrap();
        let (body, sig) = rest.split_once('.').unwrap();
        let (header, claims) = parts(&s);
        let mut crit = header.clone();
        crit["crit"] = json!(["b64"]);
        // 64 bytes end in a character with 4 spare bits: set one to spell the same bytes again.
        const URL: &str = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_";
        let last = URL.find(sig.chars().last().unwrap()).unwrap();
        assert_eq!(last & 0xf, 0);
        let respelt = format!(
            "{head}.{body}.{}{}",
            &sig[..sig.len() - 1],
            &URL[last | 1..][..1]
        );
        let huge = format!("{head}.{}.{sig}", "A".repeat(MAX_TOKEN_BYTES));
        let cases = [
            ("empty", String::new()),
            ("two parts", format!("{head}.{body}")),
            ("four parts", format!("{good}.{sig}")),
            ("over 64 KiB", huge),
            ("a padded header", format!("{head}=.{body}.{sig}")),
            (
                "a header that is not json",
                format!("bm90IGpzb24.{body}.{sig}"),
            ),
            ("a crit header", signed(&s, &crit, &claims)),
            (
                "alg given twice",
                s.sign_raw(
                    br#"{"alg":"none","alg":"EdDSA","kid":"x"}"#,
                    claims.to_string().as_bytes(),
                ),
            ),
            (
                "a signature that is not base64url",
                format!("{head}.{body}.{sig}="),
            ),
            ("a signature spelt a second way", respelt),
            (
                "claims that are not json",
                s.sign_raw(header.to_string().as_bytes(), b"not json"),
            ),
            (
                "a claim given twice",
                s.sign_raw(
                    header.to_string().as_bytes(),
                    format!(
                        "{{\"sub\":\"agent:a\",\"sub\":\"agent:b\",{}",
                        &claims.to_string()[1..]
                    )
                    .as_bytes(),
                ),
            ),
            (
                "text after the claims",
                s.sign_raw(
                    header.to_string().as_bytes(),
                    format!("{claims} {{}}").as_bytes(),
                ),
            ),
        ];
        for (what, token) in cases {
            let got = v.verify(&token, at(NOW));
            assert!(
                matches!(got, Err(TokenError::Malformed(_))),
                "{what}: {got:?}"
            );
        }
        for claim in ["sub", "iat", "exp"] {
            let mut c = claims.clone();
            c.as_object_mut().unwrap().remove(claim);
            let got = v.verify(&signed(&s, &header, &c), at(NOW));
            assert!(
                matches!(got, Err(TokenError::Malformed(_))),
                "no {claim}: {got:?}"
            );
        }
        for (claim, value) in [
            ("iat", json!(-1)),
            ("exp", json!(1.5)),
            ("network", json!("closed")),
        ] {
            let mut c = claims.clone();
            c[claim] = value;
            let got = v.verify(&signed(&s, &header, &c), at(NOW));
            assert!(
                matches!(got, Err(TokenError::Malformed(_))),
                "{claim}: {got:?}"
            );
        }
        assert!(v.verify(&good, at(NOW)).is_ok());
    }

    #[test]
    fn times_allow_60_s_of_skew_and_5_minutes_of_life() {
        let (v, s, _t) = verifier("times");
        let check = |iat: u64, exp: u64, now: u64| {
            v.verify(&s.token(&TokenSpec { iat, exp, ..spec() }), at(now))
                .map(|_| ())
        };
        assert_eq!(check(NOW, NOW + 300, NOW + 360), Ok(()));
        assert_eq!(check(NOW, NOW + 300, NOW + 361), Err(TokenError::Expired));
        assert_eq!(check(NOW + 60, NOW + 360, NOW), Ok(()));
        assert_eq!(
            check(NOW + 61, NOW + 361, NOW),
            Err(TokenError::NotYetValid)
        );
        assert_eq!(check(NOW, NOW + 301, NOW), Err(TokenError::TooLong));
        assert_eq!(check(NOW, NOW, NOW), Ok(()));
        assert!(matches!(
            check(NOW, NOW - 1, NOW),
            Err(TokenError::Malformed(_))
        ));
        assert_eq!(check(0, u64::MAX, NOW), Err(TokenError::TooLong));
        assert_eq!(
            check(u64::MAX - 10, u64::MAX, NOW),
            Err(TokenError::NotYetValid)
        );
        let (header, mut claims) = parts(&s);
        claims["nbf"] = json!(NOW + 61);
        let got = v.verify(&signed(&s, &header, &claims), at(NOW));
        assert_eq!(got, Err(TokenError::NotYetValid));
        claims["nbf"] = json!(NOW + 60);
        assert!(v.verify(&signed(&s, &header, &claims), at(NOW)).is_ok());
    }

    #[test]
    fn a_sandbox_call_needs_an_agent_of_the_compute_tool_with_a_known_plan_and_good_ids() {
        let (v, s, _t) = verifier("caller");
        let cfg = example();
        let caller = |spec: TokenSpec| v.sandbox_caller(&s.token(&spec), at(NOW), &cfg);
        let c = caller(TokenSpec {
            network: None,
            hosts: vec!["a.example".into()],
            ..spec()
        })
        .unwrap();
        assert_eq!(
            c,
            Caller {
                account: "test-a".into(),
                environment: "x".into(),
                plan: "dev".into(),
                network: Network::Mirrors,
                hosts: vec!["a.example".into()],
            }
        );
        // The claim's network as it is: the plan's limit is egress's to apply.
        let open = caller(TokenSpec {
            network: Some(Network::Open),
            ..spec()
        });
        assert_eq!(open.unwrap().network, Network::Open);
        let refused = [
            (
                TokenSpec {
                    sub: "service:registry".into(),
                    ..spec()
                },
                TokenError::WrongSubject,
            ),
            (
                TokenSpec {
                    sub: "agent:".into(),
                    ..spec()
                },
                TokenError::WrongSubject,
            ),
            (
                TokenSpec {
                    sub: "user:agent:x".into(),
                    ..spec()
                },
                TokenError::WrongSubject,
            ),
            (
                TokenSpec {
                    tool: None,
                    ..spec()
                },
                TokenError::WrongTool,
            ),
            (
                TokenSpec {
                    tool: Some("Compute".into()),
                    ..spec()
                },
                TokenError::WrongTool,
            ),
            (
                TokenSpec {
                    plan: None,
                    ..spec()
                },
                TokenError::UnknownPlan,
            ),
            (
                TokenSpec {
                    plan: Some("gold".into()),
                    ..spec()
                },
                TokenError::UnknownPlan,
            ),
            (
                TokenSpec {
                    account: "a:b".into(),
                    ..spec()
                },
                TokenError::Malformed(ACCOUNT_RULE),
            ),
            (
                TokenSpec {
                    account: String::new(),
                    ..spec()
                },
                TokenError::Malformed(ACCOUNT_RULE),
            ),
            (
                TokenSpec {
                    environment: "x:y".into(),
                    ..spec()
                },
                TokenError::Malformed(ENVIRONMENT_RULE),
            ),
            (
                TokenSpec {
                    environment: "a".repeat(65),
                    ..spec()
                },
                TokenError::Malformed(ENVIRONMENT_RULE),
            ),
        ];
        for (spec, e) in refused {
            assert_eq!(caller(spec.clone()), Err(e), "{spec:?}");
        }
    }

    #[test]
    fn the_default_environment_is_key_modes_alone() {
        let (v, s, _t) = verifier("default");
        let cfg = example();
        let caller = |environment: &str| {
            let spec = TokenSpec {
                environment: environment.into(),
                ..spec()
            };
            v.sandbox_caller(&s.token(&spec), at(NOW), &cfg)
        };
        // Its owner key is the account id alone: a key-mode account's sandboxes.
        assert_eq!(caller("default"), Err(TokenError::ReservedEnvironment));
        assert_eq!(caller("Default").unwrap().owner_key(), "test-a:Default");
        assert_eq!(caller("x").unwrap().owner_key(), "test-a:x");
    }

    #[test]
    fn only_the_admin_subject_is_an_admin() {
        let (v, s, _t) = verifier("admin");
        let admin = s.token(&TokenSpec {
            sub: "service:registry".into(),
            tool: None,
            ..spec()
        });
        assert_eq!(v.verify_admin(&admin, at(NOW)).unwrap().account, "test-a");
        let agent = s.token(&spec());
        assert_eq!(
            v.verify_admin(&agent, at(NOW)),
            Err(TokenError::WrongSubject)
        );
        let expired = s.token(&TokenSpec {
            sub: "service:registry".into(),
            ..spec()
        });
        assert_eq!(
            v.verify_admin(&expired, at(NOW + 361)),
            Err(TokenError::Expired)
        );
        // Its account names an owner key: an id, like a sandbox call's.
        for bad in ["", "a:b", "a.b"] {
            let odd = s.token(&TokenSpec {
                sub: "service:registry".into(),
                account: bad.into(),
                ..spec()
            });
            assert_eq!(
                v.verify_admin(&odd, at(NOW)),
                Err(TokenError::Malformed(ACCOUNT_RULE)),
                "{bad:?}"
            );
        }
    }

    #[test]
    fn each_refusal_names_its_reason() {
        let texts = [
            (
                TokenError::Malformed("it is not three parts"),
                "the token is malformed: it is not three parts",
            ),
            (
                TokenError::WrongAlgorithm,
                "the token's algorithm is not EdDSA",
            ),
            (
                TokenError::UnknownKey,
                "the token's key id is not in the jwks",
            ),
            (
                TokenError::BadSignature,
                "the token's signature does not verify",
            ),
            (
                TokenError::WrongIssuer,
                "the token's issuer is not the one configured",
            ),
            (
                TokenError::WrongAudience,
                "the token's audience is not the one configured",
            ),
            (TokenError::Expired, "the token expired"),
            (TokenError::NotYetValid, "the token is not valid yet"),
            (TokenError::TooLong, "the token lives over 300 s"),
            (TokenError::WrongTool, "the token's tool is not compute"),
            (
                TokenError::UnknownPlan,
                "the token's plan is not in the config",
            ),
            (
                TokenError::WrongSubject,
                "the token's subject may not make this call",
            ),
            (
                TokenError::ReservedEnvironment,
                "the token's environment default is reserved for key mode",
            ),
        ];
        for (e, text) in texts {
            assert_eq!(e.to_string(), text);
        }
    }
}
