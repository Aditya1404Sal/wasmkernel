// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! This process's thread count and resident memory, for embedders that check a machine for leaks.

/// This process's threads: Linux `Threads:` of /proc/self/status, macOS proc_pidinfo(PROC_PIDTASKINFO).pti_threadnum.
pub fn process_thread_count() -> Option<u32> {
    #[cfg(target_os = "linux")]
    return status("Threads:")?.parse().ok();
    #[cfg(target_os = "macos")]
    return u32::try_from(task_info()?.pti_threadnum).ok();
    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
    None
}

/// Resident bytes: Linux `VmRSS:`, macOS pti_resident_size.
pub fn process_rss_bytes() -> Option<u64> {
    #[cfg(target_os = "linux")]
    return status("VmRSS:")?
        .strip_suffix(" kB")?
        .trim()
        .parse::<u64>()
        .ok()?
        .checked_mul(1024);
    #[cfg(target_os = "macos")]
    return Some(task_info()?.pti_resident_size);
    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
    None
}

/// The value of the line of /proc/self/status that starts with `key`, trimmed.
#[cfg(target_os = "linux")]
fn status(key: &str) -> Option<String> {
    let text = std::fs::read_to_string("/proc/self/status").ok()?;
    let line = text.lines().find_map(|l| l.strip_prefix(key))?;
    Some(line.trim().to_string())
}

/// This process's `proc_taskinfo`.
#[cfg(target_os = "macos")]
fn task_info() -> Option<libc::proc_taskinfo> {
    let pid = libc::c_int::try_from(std::process::id()).ok()?;
    let mut info = libc::proc_taskinfo::default();
    let size = libc::c_int::try_from(std::mem::size_of_val(&info)).ok()?;
    let buf = (&raw mut info).cast::<libc::c_void>();
    // SAFETY: `buf` is `info`, `size` bytes of plain integers, and the call writes at most `size` bytes.
    let got = unsafe { libc::proc_pidinfo(pid, libc::PROC_PIDTASKINFO, 0, buf, size) };
    (got == size).then_some(info)
}

#[cfg(test)]
mod tests {
    use std::sync::mpsc;
    use std::thread;

    use super::*;

    #[test]
    fn the_counts_are_read() {
        assert!(process_rss_bytes().is_some_and(|b| b > 0));
        let threads = || process_thread_count().expect("the thread count");
        assert!(threads() >= 1);
        // Other tests start and end threads too: one of the tries falls in a quiet moment.
        let seen = (0..100).any(|_| {
            let before = threads();
            let (ready, wait_ready) = mpsc::channel();
            let (go, wait_go) = mpsc::channel::<()>();
            let t = thread::spawn(move || {
                ready.send(()).unwrap();
                let _ = wait_go.recv();
            });
            wait_ready.recv().unwrap();
            let during = threads();
            drop(go);
            t.join().unwrap();
            during == before + 1
        });
        assert!(seen, "a waiting thread never showed in the count");
    }
}
