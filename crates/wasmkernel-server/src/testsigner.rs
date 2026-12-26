// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! A signer of test tokens in Golem's place: an Ed25519 key pair, its JWKS and tokens with any
//! claims. The tests and `wasmkernel-server test-signer` use it; a deployment checks Golem's.

use std::fs::{self, OpenOptions};
use std::io::{self, Write};
use std::os::unix::fs::OpenOptionsExt;
use std::path::Path;
use std::time::{SystemTime, UNIX_EPOCH};

use ring::rand::SystemRandom;
use ring::signature::{Ed25519KeyPair, KeyPair};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};

use crate::b64;
use crate::config::Network;
use crate::token::{COMPUTE_TOOL, MAX_LIFETIME_SECS};

/// The private key, PKCS#8, mode 0600.
pub const KEY_FILE: &str = "signer.pk8";
/// The public key as a JWKS, for `jwks_file`.
pub const JWKS_FILE: &str = "jwks.json";

pub struct Signer {
    pkcs8: Vec<u8>,
    pair: Ed25519KeyPair,
}

/// Every claim of a token, and the header's `kid` and `alg` for tests that need them wrong.
/// `Default` is a good sandbox token of five minutes from now.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TokenSpec {
    pub iss: String,
    pub aud: String,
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
    /// None: the signer's own.
    pub kid: Option<String>,
    /// None: `EdDSA`. The token is signed with Ed25519 whatever this says.
    pub alg: Option<String>,
}

impl Default for TokenSpec {
    fn default() -> TokenSpec {
        let now = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map_or(0, |d| d.as_secs());
        let mut jti = [0u8; 8];
        let _ = getrandom::fill(&mut jti);
        TokenSpec {
            iss: "golem-local".into(),
            aud: "compute".into(),
            sub: "agent:test".into(),
            account: "test-a".into(),
            environment: "test".into(),
            agent_type: None,
            tool: Some(COMPUTE_TOOL.into()),
            plan: Some("dev".into()),
            network: Some(Network::Mirrors),
            hosts: Vec::new(),
            iat: now,
            exp: now + MAX_LIFETIME_SECS,
            jti: Some(hex(&jti)),
            kid: None,
            alg: None,
        }
    }
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

impl Signer {
    pub fn generate() -> Signer {
        let pkcs8 = Ed25519KeyPair::generate_pkcs8(&SystemRandom::new())
            .expect("the system's random source works");
        let pkcs8 = pkcs8.as_ref().to_vec();
        let pair = Ed25519KeyPair::from_pkcs8(&pkcs8).expect("ring reads the key it made");
        Signer { pkcs8, pair }
    }

    /// The signer `save` wrote to `dir`.
    pub fn load(dir: &Path) -> io::Result<Signer> {
        let path = dir.join(KEY_FILE);
        let pkcs8 = fs::read(&path)?;
        let pair = Ed25519KeyPair::from_pkcs8(&pkcs8).map_err(|e| {
            let why = format!("{} is not an Ed25519 PKCS#8 key: {e}", path.display());
            io::Error::new(io::ErrorKind::InvalidData, why)
        })?;
        Ok(Signer { pkcs8, pair })
    }

    /// Writes `signer.pk8` (mode 0600) and `jwks.json` into `dir`, made if missing. A key that
    /// is there already is never written over.
    pub fn save(&self, dir: &Path) -> io::Result<()> {
        fs::create_dir_all(dir)?;
        let mut key = OpenOptions::new()
            .write(true)
            .create_new(true)
            .mode(0o600)
            .open(dir.join(KEY_FILE))?;
        key.write_all(&self.pkcs8)?;
        key.sync_all()?;
        fs::write(dir.join(JWKS_FILE), self.jwks())
    }

    /// The first 16 hex digits of the SHA-256 of the public key.
    pub fn kid(&self) -> String {
        hex(&Sha256::digest(self.pair.public_key().as_ref())[..8])
    }

    /// The public key as one JWK.
    pub fn jwk(&self) -> Value {
        json!({
            "kty": "OKP",
            "crv": "Ed25519",
            "kid": self.kid(),
            "x": b64::encode_url(self.pair.public_key().as_ref()),
            "alg": "EdDSA",
            "use": "sig",
        })
    }

    /// A JWKS of the public key alone.
    pub fn jwks(&self) -> String {
        let doc = json!({"keys": [self.jwk()]});
        serde_json::to_string_pretty(&doc).unwrap_or_default() + "\n"
    }

    pub fn token(&self, spec: &TokenSpec) -> String {
        let header = json!({
            "alg": spec.alg.as_deref().unwrap_or("EdDSA"),
            "typ": "JWT",
            "kid": spec.kid.clone().unwrap_or_else(|| self.kid()),
        });
        let mut claims = json!({
            "iss": spec.iss,
            "aud": spec.aud,
            "sub": spec.sub,
            "account": spec.account,
            "environment": spec.environment,
            "hosts": spec.hosts,
            "iat": spec.iat,
            "exp": spec.exp,
        });
        let optional = [
            ("agent_type", spec.agent_type.clone().map(Value::from)),
            ("tool", spec.tool.clone().map(Value::from)),
            ("plan", spec.plan.clone().map(Value::from)),
            ("network", spec.network.map(|n| json!(n))),
            ("jti", spec.jti.clone().map(Value::from)),
        ];
        for (name, value) in optional {
            if let Some(v) = value {
                claims[name] = v;
            }
        }
        self.sign_raw(header.to_string().as_bytes(), claims.to_string().as_bytes())
    }

    /// `header.claims.signature` of the two JSON texts as given, for tests of odd shapes.
    #[doc(hidden)]
    pub fn sign_raw(&self, header: &[u8], claims: &[u8]) -> String {
        let signed = format!("{}.{}", b64::encode_url(header), b64::encode_url(claims));
        let sig = self.pair.sign(signed.as_bytes());
        format!("{signed}.{}", b64::encode_url(sig.as_ref()))
    }

    /// The raw public key.
    #[doc(hidden)]
    pub fn public_key(&self) -> [u8; 32] {
        let mut key = [0u8; 32];
        key.copy_from_slice(self.pair.public_key().as_ref());
        key
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::os::unix::fs::PermissionsExt;

    #[test]
    fn save_and_load_keep_the_key_and_never_write_over_one() {
        let dir = std::env::temp_dir().join(format!("wks-signer-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        let a = Signer::generate();
        a.save(&dir).unwrap();
        let mode = fs::metadata(dir.join(KEY_FILE))
            .unwrap()
            .permissions()
            .mode();
        assert_eq!(mode & 0o777, 0o600);
        let back = Signer::load(&dir).unwrap();
        assert_eq!(back.kid(), a.kid());
        assert_eq!(back.public_key(), a.public_key());
        assert_eq!(fs::read_to_string(dir.join(JWKS_FILE)).unwrap(), a.jwks());

        let e = Signer::generate().save(&dir).unwrap_err();
        assert_eq!(e.kind(), io::ErrorKind::AlreadyExists);
        assert_eq!(Signer::load(&dir).unwrap().kid(), a.kid());
        fs::write(dir.join(KEY_FILE), b"not a key").unwrap();
        let e = Signer::load(&dir).err().unwrap();
        assert_eq!(e.kind(), io::ErrorKind::InvalidData);
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn the_kid_is_16_hex_digits_of_the_public_keys_sha256() {
        let s = Signer::generate();
        let digest = Sha256::digest(s.public_key());
        assert_eq!(s.kid(), hex(&digest[..8]));
        assert_eq!(s.kid().len(), 16);
        assert_ne!(s.kid(), Signer::generate().kid());
        let jwk = s.jwk();
        assert_eq!(jwk["kid"], s.kid());
        assert_eq!(
            b64::decode_url(jwk["x"].as_str().unwrap()).unwrap(),
            s.public_key()
        );
    }
}
