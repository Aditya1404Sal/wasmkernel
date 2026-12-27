// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The caller a request's `Authorization: Bearer` stands for: a key of `[[accounts]]` (key
//! mode, environment `default`) or a signed token (token mode). A key is tried first; a
//! deployment turns the keys off. An admin call needs the admin key or an admin token.

use std::fmt;
use std::time::SystemTime;

use axum::http::HeaderMap;
use axum::http::header::AUTHORIZATION;

use crate::caller::Caller;
use crate::config::{ConfigError, ServerConfig};
use crate::token::{TokenError, TokenVerifier};

/// Checks credentials by the config's `[auth]`.
pub struct Auth {
    tokens: Option<TokenVerifier>,
}

/// Why a request has no caller: each is 401 `unauthorized` with its `Display` text.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Refused {
    /// Key mode alone: no key, or one no account has.
    Key,
    /// Token mode: no bearer value.
    NoToken,
    Token(TokenError),
}

impl fmt::Display for Refused {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Key => f.write_str("missing or unknown key: send Authorization: Bearer <key>"),
            Self::NoToken => f.write_str("missing token: send Authorization: Bearer <token>"),
            Self::Token(e) => e.fmt(f),
        }
    }
}

/// Who an admin call is.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Admin {
    /// Key mode's admin key: the call names the account.
    Key,
    /// A token of Golem's own services, for the account of its claim.
    Token { account: String },
}

/// The value of `Authorization: Bearer <value>`; None without one or with another scheme.
pub fn bearer(headers: &HeaderMap) -> Option<&str> {
    let value = headers.get(AUTHORIZATION)?.to_str().ok()?;
    let (scheme, value) = value.split_once(' ')?;
    scheme
        .eq_ignore_ascii_case("bearer")
        .then_some(value.trim())
}

impl Auth {
    /// With `[auth.tokens]`, loads its JWKS: one that cannot be loaded fails the start.
    pub fn new(cfg: &ServerConfig) -> Result<Auth, ConfigError> {
        let tokens = cfg
            .auth
            .tokens
            .as_ref()
            .map(TokenVerifier::new)
            .transpose()?;
        Ok(Auth { tokens })
    }

    /// The verifier of token mode, for the admin routes and the tests.
    pub fn tokens(&self) -> Option<&TokenVerifier> {
        self.tokens.as_ref()
    }

    /// The caller of a sandbox call with `bearer`, checked at `now`. A reload of the JWKS for
    /// a new `kid` can block it for the fetch's timeout.
    pub fn caller(
        &self,
        cfg: &ServerConfig,
        bearer: Option<&str>,
        now: SystemTime,
    ) -> Result<Caller, Refused> {
        if cfg.auth.keys
            && let Some(account) = bearer.and_then(|key| cfg.account_by_key(key))
        {
            return Ok(Caller::from_account(account, cfg));
        }
        let Some(tokens) = &self.tokens else {
            return Err(Refused::Key);
        };
        let token = bearer.ok_or(Refused::NoToken)?;
        tokens
            .sandbox_caller(token, now, cfg)
            .map_err(Refused::Token)
    }

    /// The caller of an admin call with `bearer`, checked at `now`: the admin key of key mode,
    /// else a token whose `sub` is the admin subject. No account key or agent token passes.
    pub fn admin(
        &self,
        cfg: &ServerConfig,
        bearer: Option<&str>,
        now: SystemTime,
    ) -> Result<Admin, Refused> {
        if bearer.is_some_and(|key| cfg.is_admin_key(key)) {
            return Ok(Admin::Key);
        }
        let Some(tokens) = &self.tokens else {
            return Err(Refused::Key);
        };
        let token = bearer.ok_or(Refused::NoToken)?;
        let claims = tokens.verify_admin(token, now).map_err(Refused::Token)?;
        Ok(Admin::Token {
            account: claims.account,
        })
    }
}
