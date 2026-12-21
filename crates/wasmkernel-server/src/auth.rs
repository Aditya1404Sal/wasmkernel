// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Bearer keys: the account a request's key belongs to.

use axum::http::HeaderMap;
use axum::http::header::AUTHORIZATION;

use crate::config::{Account, ServerConfig};

/// The account of `Authorization: Bearer <key>`; None without a header, with another scheme or
/// with a key no account has.
pub fn authenticate<'a>(cfg: &'a ServerConfig, headers: &HeaderMap) -> Option<&'a Account> {
    let value = headers.get(AUTHORIZATION)?.to_str().ok()?;
    let (scheme, key) = value.split_once(' ')?;
    if !scheme.eq_ignore_ascii_case("bearer") {
        return None;
    }
    cfg.account_by_key(key.trim())
}
