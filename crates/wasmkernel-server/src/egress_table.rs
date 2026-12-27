// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Each owner's network and hosts as the service last sent them (`Machines::set_egress`). It
//! lives with the machines; the egress policy reads it on the library's threads, so a read takes
//! one lock and does no I/O.

use std::collections::HashMap;
use std::sync::{Arc, Mutex, MutexGuard};

use crate::config::Network;

type Lists = HashMap<String, (Network, Vec<String>)>;

/// The lists by owner key, shared by the machines and every profile's egress policy.
#[derive(Clone, Default)]
pub struct EgressTable {
    inner: Arc<Mutex<Lists>>,
}

impl EgressTable {
    pub fn new() -> EgressTable {
        EgressTable::default()
    }

    fn lock(&self) -> MutexGuard<'_, Lists> {
        self.inner.lock().unwrap_or_else(|e| e.into_inner())
    }

    /// Replaces the entry of `owner_key`.
    pub fn set(&self, owner_key: &str, network: Network, hosts: &[String]) {
        self.lock()
            .insert(owner_key.to_string(), (network, hosts.to_vec()));
    }

    pub fn get(&self, owner_key: &str) -> Option<(Network, Vec<String>)> {
        self.lock().get(owner_key).cloned()
    }
}
