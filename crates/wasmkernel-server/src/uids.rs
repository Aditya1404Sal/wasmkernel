// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The uid of each account's worker, in `<state_dir>/uids.json`: given on first use, never given
//! again to another account, and kept across restarts, so a worker finds its folder,
//! `<state_dir>/workers/<uid>/`, and its saves in it. Also the check that a user namespace maps
//! the range.

use std::collections::BTreeMap;
use std::fs;
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::sync::{Mutex, MutexGuard};

use crate::service::ServiceError;

const FILE: &str = "uids.json";

/// The accounts' uids, from `first..first + count`.
pub struct Uids {
    path: PathBuf,
    first: u32,
    count: u32,
    given: Mutex<BTreeMap<String, u32>>,
}

fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(|e| e.into_inner())
}

impl Uids {
    /// The uids given so far. A file that cannot be read, or that gives one uid twice, is an
    /// error: a guess could give an account another's folder.
    pub fn load(state_dir: &Path, first: u32, count: u32) -> Result<Uids, String> {
        let path = state_dir.join(FILE);
        let given: BTreeMap<String, u32> = match fs::read(&path) {
            Ok(bytes) => serde_json::from_slice(&bytes)
                .map_err(|e| format!("{} is not a map of accounts to uids: {e}", path.display()))?,
            Err(e) if e.kind() == io::ErrorKind::NotFound => BTreeMap::new(),
            Err(e) => return Err(format!("cannot read {}: {e}", path.display())),
        };
        let mut seen = std::collections::BTreeSet::new();
        if let Some((account, uid)) = given.iter().find(|(_, uid)| !seen.insert(**uid)) {
            return Err(format!(
                "{} gives the uid {uid} twice, the second time to {account}",
                path.display()
            ));
        }
        Ok(Uids {
            path,
            first,
            count,
            given: Mutex::new(given),
        })
    }

    /// The refusal of a range that leaves out a uid already given: that account's new uid could
    /// not read its folder, which is the old uid's (mode 0700), so its kept sandboxes would be lost.
    pub fn check_range(&self) -> Result<(), String> {
        let last = u64::from(self.first) + u64::from(self.count) - 1;
        let given = lock(&self.given);
        let mut outside = given
            .iter()
            .filter(|(_, uid)| !(u64::from(self.first)..=last).contains(&u64::from(**uid)));
        let Some((account, uid)) = outside.next() else {
            return Ok(());
        };
        Err(format!(
            "{} gives {} account(s) a uid outside first_uid = {}, uid_count = {} (account \
             {account} has uid {uid}); a new uid could not read the old folder, so move those \
             accounts before the range is narrowed",
            self.path.display(),
            outside.count() + 1,
            self.first,
            self.count
        ))
    }

    /// The uid of `account`: its own, else the lowest free one of the range, saved before it is
    /// given. With none free, `ServerFull`.
    pub fn of(&self, account: &str) -> Result<u32, ServiceError> {
        let mut given = lock(&self.given);
        if let Some(uid) = given.get(account) {
            return Ok(*uid);
        }
        let taken: std::collections::BTreeSet<u32> = given.values().copied().collect();
        let last = self.first + (self.count - 1);
        let Some(uid) = (self.first..=last).find(|uid| !taken.contains(uid)) else {
            return Err(ServiceError::ServerFull(format!(
                "the pod runs sandboxes for as many accounts as it has uids ({})",
                self.count
            )));
        };
        given.insert(account.to_string(), uid);
        if let Err(e) = write_atomically(&self.path, &given) {
            given.remove(account);
            return Err(ServiceError::Internal(format!(
                "the uid of account {account} was not saved in {}: {e}",
                self.path.display()
            )));
        }
        Ok(uid)
    }
}

/// `given` in `path` through a temporary file and a rename, so a crash leaves the old file or
/// the new one.
fn write_atomically(path: &Path, given: &BTreeMap<String, u32>) -> io::Result<()> {
    let text = serde_json::to_vec_pretty(given).map_err(io::Error::other)?;
    let tmp = path.with_extension("json.tmp");
    let mut file = fs::File::create(&tmp)?;
    file.write_all(&text)?;
    file.sync_all()?;
    drop(file);
    fs::rename(&tmp, path)?;
    if let Some(dir) = path.parent() {
        fs::File::open(dir)?.sync_all()?;
    }
    Ok(())
}

/// Whether `/proc/self/uid_map`'s text maps `uid` (lines of `inside outside count`).
pub fn mapped(map: &str, uid: u32) -> bool {
    map.lines().any(|line| {
        let mut fields = line.split_whitespace().map(str::parse::<u64>);
        match (fields.next(), fields.next(), fields.next()) {
            (Some(Ok(inside)), Some(Ok(_)), Some(Ok(count))) => {
                (inside..inside + count).contains(&u64::from(uid))
            }
            _ => false,
        }
    })
}

/// The refusal of a range that the uid map at `map_path` (its text `map`) does not map: the
/// builder's uid, `first - 1`, and the last uid must both be mapped.
pub fn check_mapped(map_path: &str, map: &str, first: u32, count: u32) -> Result<(), String> {
    let (builder, last) = (first - 1, first + (count - 1));
    for uid in [builder, last] {
        if !mapped(map, uid) {
            return Err(format!(
                "{map_path} does not map uid {uid}, so the workers of [sandboxes] first_uid = \
                 {first}, uid_count = {count} (the builder at {builder}, the last at {last}) \
                 cannot run as their own uids; the map is: {}",
                map.split_whitespace().collect::<Vec<_>>().join(" ")
            ));
        }
    }
    Ok(())
}

/// The warning for the identity map at `map_path` (its text `map`), `0 0 4294967295`: the pod
/// has no user namespace, so the two capabilities reach every uid of the node.
pub fn identity_warning(map_path: &str, map: &str) -> Option<String> {
    let fields: Vec<&str> = map.split_whitespace().collect();
    (fields == ["0", "0", "4294967295"]).then(|| {
        format!(
            "{map_path} is the identity map (0 0 4294967295): the pod has no user namespace \
             (hostUsers: false is not in effect), so its uid 0 is the node's root and SETUID and \
             SETGID reach every uid of the node; spec 12 item 7 leaves this grant to the \
             operators (deploy/README.md)"
        )
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn dir(name: &str) -> PathBuf {
        let d = std::env::temp_dir().join(format!("wks-uids-{}-{name}", std::process::id()));
        let _ = fs::remove_dir_all(&d);
        fs::create_dir_all(&d).unwrap();
        d
    }

    #[test]
    fn each_account_keeps_its_uid_across_loads() {
        let d = dir("keep");
        let uids = Uids::load(&d, 10_000, 3).unwrap();
        assert_eq!(uids.of("a"), Ok(10_000));
        assert_eq!(uids.of("b"), Ok(10_001));
        assert_eq!(uids.of("a"), Ok(10_000));
        // No temporary file is left, and a new load gives the same uids.
        let names: Vec<_> = fs::read_dir(&d)
            .unwrap()
            .flatten()
            .map(|e| e.file_name())
            .collect();
        assert_eq!(names, ["uids.json"]);
        let again = Uids::load(&d, 10_000, 3).unwrap();
        assert_eq!((again.of("b"), again.of("a")), (Ok(10_001), Ok(10_000)));
        assert_eq!(again.of("c"), Ok(10_002));
        let full = again.of("d").unwrap_err();
        assert!(
            matches!(&full, ServiceError::ServerFull(t) if t.contains("(3)")),
            "{full:?}"
        );
        assert_eq!(again.of("c"), Ok(10_002));
        let _ = fs::remove_dir_all(&d);
    }

    #[test]
    fn the_lowest_free_uid_is_given_and_a_bad_file_is_refused() {
        let d = dir("bad");
        fs::write(d.join(FILE), r#"{"x": 10001}"#).unwrap();
        let uids = Uids::load(&d, 10_000, 5).unwrap();
        assert_eq!((uids.of("y"), uids.of("z")), (Ok(10_000), Ok(10_002)));
        fs::write(d.join(FILE), r#"{"x": 7, "y": 7}"#).unwrap();
        let e = Uids::load(&d, 10_000, 5).err().unwrap();
        assert!(e.contains("gives the uid 7 twice"), "{e}");
        fs::write(d.join(FILE), "[1]").unwrap();
        let e = Uids::load(&d, 10_000, 5).err().unwrap();
        assert!(e.contains("is not a map of accounts to uids"), "{e}");
        let _ = fs::remove_dir_all(&d);
    }

    #[test]
    fn a_range_that_leaves_out_a_stored_uid_is_refused() {
        let d = dir("narrow");
        fs::write(d.join(FILE), r#"{"a": 10000, "z": 10009, "y": 10004}"#).unwrap();
        let wide = Uids::load(&d, 10_000, 10).unwrap();
        assert_eq!(wide.check_range(), Ok(()));
        let narrow = Uids::load(&d, 10_000, 4).unwrap();
        let e = narrow.check_range().unwrap_err();
        assert_eq!(
            e,
            format!(
                "{} gives 2 account(s) a uid outside first_uid = 10000, uid_count = 4 (account \
                 y has uid 10004); a new uid could not read the old folder, so move those \
                 accounts before the range is narrowed",
                d.join(FILE).display()
            )
        );
        let above = Uids::load(&d, 10_001, 20).unwrap();
        assert!(
            above
                .check_range()
                .unwrap_err()
                .contains("(account a has uid 10000)")
        );
        let _ = fs::remove_dir_all(&d);
    }

    #[test]
    fn the_uid_map_must_map_the_builder_and_the_last_uid() {
        // A user-namespaced pod: ids 0 to 65535 only.
        let pod = "         0     100000      65536\n";
        assert!(check_mapped("/proc/self/uid_map", pod, 10_000, 50_000).is_ok());
        let e = check_mapped("/proc/self/uid_map", pod, 200_000, 50_000).unwrap_err();
        assert!(
            e.starts_with("/proc/self/uid_map does not map uid 199999"),
            "{e}"
        );
        assert!(e.ends_with("the map is: 0 100000 65536"), "{e}");
        let e = check_mapped("/proc/self/uid_map", pod, 10_000, 60_000).unwrap_err();
        assert!(e.contains("does not map uid 69999"), "{e}");
        // No user namespace: every id.
        let host = "0 0 4294967295\n";
        assert!(check_mapped("/proc/self/uid_map", host, 200_000, 50_000).is_ok());
        assert!(!mapped("", 0));
        assert!(mapped("0 0 1\n5 9 2\n", 6) && !mapped("0 0 1\n5 9 2\n", 7));
    }

    #[test]
    fn the_identity_map_gets_a_warning() {
        let map = "/proc/self/uid_map";
        let w = identity_warning(map, "         0          0 4294967295\n").unwrap();
        assert!(
            w.starts_with("/proc/self/uid_map is the identity map"),
            "{w}"
        );
        assert!(
            w.contains("hostUsers: false") && w.contains("spec 12 item 7"),
            "{w}"
        );
        for other in ["0 100000 65536\n", "0 0 65536\n", ""] {
            assert_eq!(identity_warning(map, other), None, "{other:?}");
        }
    }
}
