// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Bearer keys: the caller a request's key stands for.

use axum::http::HeaderMap;
use axum::http::header::AUTHORIZATION;

use crate::caller::Caller;
use crate::config::ServerConfig;

/// The caller of `Authorization: Bearer <key>`: its account in environment `default`. None
/// without a header, with another scheme or with a key no account has.
pub fn authenticate(cfg: &ServerConfig, headers: &HeaderMap) -> Option<Caller> {
    let value = headers.get(AUTHORIZATION)?.to_str().ok()?;
    let (scheme, key) = value.split_once(' ')?;
    if !scheme.eq_ignore_ascii_case("bearer") {
        return None;
    }
    let account = cfg.account_by_key(key.trim())?;
    Some(Caller::from_account(account, cfg))
}
