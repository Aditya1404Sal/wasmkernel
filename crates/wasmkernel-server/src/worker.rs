// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! `wasmkernel-server worker`: the sandboxes of one account, in a process of its own that the
//! supervisor started, as the account's uid when the pod confines. Before it starts a thread it
//! reads its config, makes its folder `<state_dir>/workers/<uid>/` (mode 0700), takes the
//! listener the supervisor handed it as fd 3 (it reads no secret: only the supervisor can reach
//! that socket), and confines itself (`confine`). It then serves the internal API over its own
//! `LocalMachines` in that folder, for its account only, with the bases and the kernel cache of
//! `<state_dir>/shared/`, which it only reads, and answers `GET /internal/v1/_quiet` with how long
//! it has had no live sandbox and no call. At SIGTERM, which the supervisor also sends once it has
//! been quiet for `worker_idle_secs`, it saves its running sandboxes known as kept, shuts its
//! profiles down and ends; suspended and saved sandboxes stay for the next worker.
//!
//! A worker of a pod with `[sandboxes] doh` resolves its sandboxes' names over HTTPS (`doh`).
//!
//! `worker --probe`, started as uid 0, drops to its `--uid` as the supervisor's spawn does,
//! confines itself as a worker, tries one thing and prints `ok`, `errno N` or what failed.
//! `builder --probe` confines itself as a builder of its `--out` folder instead.

use std::fs;
use std::io;
use std::os::fd::{FromRawFd, RawFd};
use std::os::unix::fs::{DirBuilderExt, FileTypeExt, MetadataExt, PermissionsExt};
use std::os::unix::net::UnixListener;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::Duration;

use crate::bases;
use crate::clock::SystemClock;
use crate::config::{Mode, ServerConfig};
use crate::internal::{self, InternalApi};
use crate::lifetime::{self, Ticks};
use crate::local::LocalMachines;
use crate::supervisor::{StartError, sys};

/// How often a worker looks at its sandboxes and at its parent.
const LOOK_EVERY: Duration = Duration::from_millis(500);

/// The command line of a worker.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WorkerArgs {
    pub config: PathBuf,
    pub account: String,
    pub uid: u32,
    pub socket_fd: RawFd,
}

/// The one thing a probe tries.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Probe {
    /// Open and read a file, or open a folder.
    Read(PathBuf),
    /// Append a line to a file, made if missing.
    Write(PathBuf),
    /// A TCP connect to `HOST:PORT`.
    Connect(String),
    Ptrace,
    /// A new user namespace.
    Unshare,
    /// A raw `clone` into a new user namespace.
    CloneNewUser,
    /// A `clone3` into a new user namespace.
    Clone3,
    /// Load the kernel of each kernel set from the shared cache, as a worker's start does.
    Cache,
    /// The library's read of `vm.max_map_count`.
    Maps,
    /// The IPv4 addresses of a name, as a sandbox's lookup gets them.
    Resolve(String),
    /// A socket of one of `SOCKET_KINDS`.
    Socket(String),
    /// A socket pair of one of `SOCKET_KINDS`.
    SocketPair(String),
    /// The count of the host's IPv4 addresses, which a sandbox's network reads to refuse them.
    Addresses,
}

/// The kinds of socket of a `socket` or `socketpair` probe.
pub const SOCKET_KINDS: [&str; 8] = [
    "unix",
    "inet",
    "inet6",
    "netlink-route",
    "netlink-diag",
    "vsock",
    "packet",
    "alg",
];

/// The command line of a probe.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProbeArgs {
    pub config: PathBuf,
    pub uid: u32,
    pub probe: Probe,
    /// A builder's probe: the build folder it makes and is confined to. None: a worker's.
    pub out: Option<PathBuf>,
}

/// The worker, until a signal stops it. Everything before the runtime runs on the one thread.
pub fn main(args: WorkerArgs) -> Result<(), StartError> {
    let failed = |e: String| StartError::Failed(e);
    let mut cfg =
        ServerConfig::load_for(&args.config, Mode::Sandboxes).map_err(|e| failed(e.to_string()))?;
    let confine = cfg.sandboxes.as_ref().is_some_and(|s| s.confine);
    if confine && (sys::euid() != args.uid || sys::uid() != args.uid) {
        return Err(StartError::Refused(format!(
            "a confined worker runs as its --uid {}, not as uid {}",
            args.uid,
            sys::euid()
        )));
    }
    let folder = cfg.state_dir.join("workers").join(args.uid.to_string());
    own_folder(&folder).map_err(StartError::Refused)?;
    let listener = take_socket(args.socket_fd).map_err(StartError::Refused)?;
    resolvers(&cfg).map_err(failed)?;
    #[cfg(target_os = "linux")]
    confined(confine, || crate::confine::Rules::worker(&cfg, &folder))
        .map_err(StartError::Refused)?;
    #[cfg(not(target_os = "linux"))]
    confined(confine).map_err(StartError::Refused)?;
    let shared = bases::shared_dir(&cfg.state_dir);
    cfg.state_dir = folder;
    let rt = tokio::runtime::Builder::new_multi_thread()
        .enable_all()
        .build()
        .map_err(|e| failed(format!("no runtime: {e}")))?;
    rt.block_on(run(Arc::new(cfg), shared, listener, args.account))
}

async fn run(
    cfg: Arc<ServerConfig>,
    shared: PathBuf,
    listener: UnixListener,
    account: String,
) -> Result<(), StartError> {
    let failed = |e: String| StartError::Failed(e);
    let listener = listener
        .set_nonblocking(true)
        .and_then(|()| tokio::net::UnixListener::from_std(listener))
        .map_err(|e| failed(format!("the listener: {e}")))?;
    let started = tokio::task::spawn_blocking(move || {
        LocalMachines::start_shared(cfg, Arc::new(SystemClock), shared)
    });
    let local = Arc::new(
        started
            .await
            .map_err(|e| failed(format!("the sandboxes did not start: {e}")))?,
    );
    let api = InternalApi::worker(local.clone(), &account);
    let ticks = Ticks::closing_idle(local.clone()).map_err(|e| failed(format!("no sweep: {e}")))?;
    tokio::spawn(watch(api.clone(), local, account));
    let served = internal::serve(listener, api.clone(), lifetime::stop_signal()).await;
    let down = tokio::task::spawn_blocking(move || {
        ticks.stop();
        api.shutdown();
    });
    let down = down.await;
    served.map_err(|e| failed(e.to_string()))?;
    down.map_err(|e| failed(format!("the shutdown failed: {e}")))
}

/// The pod's resolvers over HTTPS, if its config names any, for this process's lookups; before
/// it confines and before any machine starts.
pub(crate) fn resolvers(cfg: &ServerConfig) -> Result<(), String> {
    let urls = cfg.sandboxes.as_ref().map_or(&[][..], |s| &s.doh[..]);
    crate::doh::install(urls)
}

/// Confines this process by `rules` when `confine`, never as uid 0. Before any thread starts.
#[cfg(target_os = "linux")]
pub(crate) fn confined(
    confine: bool,
    rules: impl FnOnce() -> io::Result<crate::confine::Rules>,
) -> Result<(), String> {
    if !confine {
        return Ok(());
    }
    if sys::euid() == 0 {
        return Err("with confine = true this process runs as a uid of its own, not uid 0".into());
    }
    let rules = rules().map_err(|e| format!("the confinement's paths: {e}"))?;
    crate::confine::confine(&rules)
}

#[cfg(not(target_os = "linux"))]
pub(crate) fn confined(confine: bool) -> Result<(), String> {
    match confine {
        true => Err("[sandboxes] confine = true needs Linux".into()),
        false => Ok(()),
    }
}

/// The probe: started as uid 0 it drops to `args.uid` as the spawn does, makes or checks its
/// folder and confines itself as a worker (or as a builder of `args.out`), then tries its one
/// thing. Its answer's line.
#[cfg(target_os = "linux")]
pub fn probe(args: &ProbeArgs) -> Result<String, StartError> {
    use crate::confine::Rules;
    let failed = |e: String| StartError::Failed(e);
    let cfg =
        ServerConfig::load_for(&args.config, Mode::Sandboxes).map_err(|e| failed(e.to_string()))?;
    if sys::euid() != args.uid {
        crate::confine::drop_to(args.uid)
            .and_then(|()| crate::confine::no_new_privs())
            .map_err(|e| failed(format!("cannot run as uid {}: {e}", args.uid)))?;
    }
    let folder = cfg.state_dir.join("workers").join(args.uid.to_string());
    // A builder's folder, held until the probe ends, as a builder holds it.
    let _held = match &args.out {
        Some(out) => Some(bases::own_build_folder(out).map_err(StartError::Refused)?),
        None => {
            own_folder(&folder).map_err(StartError::Refused)?;
            None
        }
    };
    resolvers(&cfg).map_err(failed)?;
    let rules = || match &args.out {
        Some(out) => Rules::builder(&cfg, out),
        None => Rules::worker(&cfg, &folder),
    };
    confined(true, rules).map_err(StartError::Refused)?;
    Ok(tried(&args.probe, &cfg))
}

#[cfg(not(target_os = "linux"))]
pub fn probe(_args: &ProbeArgs) -> Result<String, StartError> {
    Err(StartError::Refused(
        "the probes confine, which needs Linux".into(),
    ))
}

#[cfg(target_os = "linux")]
fn tried(probe: &Probe, cfg: &ServerConfig) -> String {
    use std::io::{Read, Write};
    const CONNECT_TIME: Duration = Duration::from_secs(5);
    let answer = |done: io::Result<()>| match done {
        Ok(()) => "ok".to_string(),
        Err(e) => match e.raw_os_error() {
            Some(n) => format!("errno {n}"),
            None => format!("failed: {e}"),
        },
    };
    let last = || io::Error::last_os_error();
    match probe {
        Probe::Read(path) => {
            answer(
                fs::File::open(path).and_then(|mut f| match f.metadata()?.is_file() {
                    true => f.read_to_end(&mut Vec::new()).map(drop),
                    false => Ok(()),
                }),
            )
        }
        Probe::Write(path) => answer(
            fs::OpenOptions::new()
                .append(true)
                .create(true)
                .open(path)
                .and_then(|mut f| f.write_all(b"probe\n")),
        ),
        Probe::Connect(to) => answer(std::net::ToSocketAddrs::to_socket_addrs(to).and_then(
            |mut a| {
                let addr = a
                    .next()
                    .ok_or_else(|| io::Error::other(format!("{to} has no address")))?;
                std::net::TcpStream::connect_timeout(&addr, CONNECT_TIME).map(drop)
            },
        )),
        // SAFETY: PTRACE_TRACEME takes no other argument.
        Probe::Ptrace => answer(
            match unsafe { libc::ptrace(libc::PTRACE_TRACEME, 0, 0, 0) } {
                0 => Ok(()),
                _ => Err(last()),
            },
        ),
        // SAFETY: unshare takes flags only.
        Probe::Unshare => answer(match unsafe { libc::unshare(libc::CLONE_NEWUSER) } {
            0 => Ok(()),
            _ => Err(last()),
        }),
        Probe::CloneNewUser => {
            let (flags, none) = (
                (libc::CLONE_NEWUSER | libc::SIGCHLD) as libc::c_ulong,
                0usize,
            );
            // SAFETY: with no stack a raw clone is a fork; the child ends at once (`forked`).
            answer(forked(unsafe {
                libc::syscall(libc::SYS_clone, flags, none, none, none, none)
            }))
        }
        Probe::Clone3 => {
            // A clone_args of version 0: flags, pidfd, child_tid, parent_tid, exit_signal,
            // stack, stack_size, tls.
            let args = [
                libc::CLONE_NEWUSER as u64,
                0,
                0,
                0,
                libc::SIGCHLD as u64,
                0,
                0,
                0,
            ];
            let size = std::mem::size_of_val(&args);
            // SAFETY: `args` is a clone_args of `size` bytes; the child ends at once (`forked`).
            answer(forked(unsafe {
                libc::syscall(libc::SYS_clone3, args.as_ptr(), size)
            }))
        }
        Probe::Cache => match bases::precompile(cfg, &bases::shared_dir(&cfg.state_dir)) {
            Ok(()) => "ok".into(),
            Err(e) => format!("failed: {e}"),
        },
        Probe::Maps => match wasmkernel_sandbox::maps::read_max_map_count() {
            Some(n) => format!("ok {n}"),
            None => "none".into(),
        },
        Probe::Resolve(name) => match crate::doh::lookup(name) {
            Ok(addrs) => {
                let addrs: Vec<String> = addrs.iter().map(ToString::to_string).collect();
                format!("ok {}", addrs.join(" "))
            }
            Err(wasmkernel::LookupError::NotFound) => "not found".into(),
            Err(wasmkernel::LookupError::Failed(why)) => format!("failed: {why}"),
        },
        Probe::Socket(kind) | Probe::SocketPair(kind) => {
            let Some((family, kind, protocol)) = socket_of(kind) else {
                return format!("failed: no socket kind {kind}");
            };
            let mut fds: [libc::c_int; 2] = [-1, -1];
            let kind = kind | libc::SOCK_CLOEXEC;
            // SAFETY: plain calls with a two-fd array to fill; each fd made is closed below.
            let made = unsafe {
                match probe {
                    Probe::SocketPair(_) => {
                        libc::socketpair(family, kind, protocol, fds.as_mut_ptr())
                    }
                    _ => {
                        fds[0] = libc::socket(family, kind, protocol);
                        fds[0]
                    }
                }
            };
            let done = if made < 0 { Err(last()) } else { Ok(()) };
            for fd in fds.into_iter().filter(|fd| *fd >= 0) {
                // SAFETY: an fd this probe made, closed once.
                unsafe { libc::close(fd) };
            }
            answer(done)
        }
        Probe::Addresses => {
            let mut head: *mut libc::ifaddrs = std::ptr::null_mut();
            // SAFETY: `head` is an out-pointer; on success the list is freed below.
            if unsafe { libc::getifaddrs(&mut head) } != 0 {
                return answer(Err(last()));
            }
            let (mut count, mut cur) = (0, head);
            while !cur.is_null() {
                // SAFETY: a node of the list, alive until `freeifaddrs`; a non-null address
                // points to a sockaddr.
                let ifa = unsafe { &*cur };
                let family =
                    (!ifa.ifa_addr.is_null()).then(|| unsafe { (*ifa.ifa_addr).sa_family });
                count += usize::from(family.is_some_and(|f| i32::from(f) == libc::AF_INET));
                cur = ifa.ifa_next;
            }
            // SAFETY: the list of a successful `getifaddrs`, freed once.
            unsafe { libc::freeifaddrs(head) };
            format!("ok {count}")
        }
    }
}

/// The family, type and protocol of a socket kind of `SOCKET_KINDS`.
#[cfg(target_os = "linux")]
fn socket_of(kind: &str) -> Option<(libc::c_int, libc::c_int, libc::c_int)> {
    Some(match kind {
        "unix" => (libc::AF_UNIX, libc::SOCK_STREAM, 0),
        "inet" => (libc::AF_INET, libc::SOCK_STREAM, 0),
        "inet6" => (libc::AF_INET6, libc::SOCK_DGRAM, 0),
        "netlink-route" => (libc::AF_NETLINK, libc::SOCK_RAW, libc::NETLINK_ROUTE),
        "netlink-diag" => (libc::AF_NETLINK, libc::SOCK_RAW, libc::NETLINK_SOCK_DIAG),
        "vsock" => (libc::AF_VSOCK, libc::SOCK_STREAM, 0),
        "packet" => (libc::AF_PACKET, libc::SOCK_DGRAM, 0),
        "alg" => (libc::AF_ALG, libc::SOCK_SEQPACKET, 0),
        _ => return None,
    })
}

/// A fork-like clone's return in the parent: the child, which sees 0, exits at once, and is
/// reaped.
#[cfg(target_os = "linux")]
fn forked(pid: libc::c_long) -> io::Result<()> {
    match pid {
        -1 => Err(io::Error::last_os_error()),
        // SAFETY: the child of a clone without CLONE_VM ends at once, running no destructor.
        0 => unsafe { libc::_exit(0) },
        pid => {
            // SAFETY: waits for the child just made; a null status pointer is allowed.
            unsafe { libc::waitpid(pid as libc::pid_t, std::ptr::null_mut(), 0) };
            Ok(())
        }
    }
}

/// Notes a live sandbox in the API's quiet time. If the worker's parent, the supervisor, ends,
/// the worker ends at once: the next supervisor starts another.
async fn watch(api: Arc<InternalApi>, local: Arc<LocalMachines>, account: String) {
    let parent = std::os::unix::process::parent_id();
    let mut every = tokio::time::interval(LOOK_EVERY);
    loop {
        every.tick().await;
        if std::os::unix::process::parent_id() != parent {
            eprintln!(
                "wasmkernel-server: the worker of account {account} lost its supervisor; it ends"
            );
            std::process::exit(1);
        }
        if local.profiles().busy() {
            api.note_busy();
        }
    }
}

/// Makes `dir`, the worker's own folder (mode 0700), unless it is there: then it must be a real
/// folder of this uid with that mode.
fn own_folder(dir: &Path) -> Result<(), String> {
    match fs::DirBuilder::new().mode(0o700).create(dir) {
        Ok(()) => {}
        Err(e) if e.kind() == io::ErrorKind::AlreadyExists => {}
        Err(e) => {
            return Err(format!(
                "cannot make the worker's folder {}: {e}",
                dir.display()
            ));
        }
    }
    let meta = fs::symlink_metadata(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let mode = meta.permissions().mode() & 0o7777;
    if !meta.is_dir() || meta.uid() != sys::euid() || mode != 0o700 {
        return Err(format!(
            "{} is not the worker's own folder of mode 0700: a {} of uid {}, mode {mode:o}",
            dir.display(),
            match meta.file_type() {
                t if t.is_symlink() => "link",
                t if t.is_dir() => "folder",
                _ => "file",
            },
            meta.uid()
        ));
    }
    Ok(())
}

/// The listener the supervisor handed over as `fd`; checked open and a socket before it is
/// taken.
fn take_socket(fd: RawFd) -> Result<UnixListener, String> {
    let meta = fs::metadata(format!("/dev/fd/{fd}"))
        .map_err(|e| format!("--socket-fd {fd} is not open: {e}"))?;
    if !meta.file_type().is_socket() {
        return Err(format!("--socket-fd {fd} is not a socket"));
    }
    // SAFETY: `fd` is open, and nothing else in this process owns it: it came from the spawn.
    Ok(unsafe { UnixListener::from_raw_fd(fd) })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_worker_takes_only_its_own_folder_of_mode_0700() {
        let tmp = std::env::temp_dir().join(format!("wks-own-{}", std::process::id()));
        let _ = fs::remove_dir_all(&tmp);
        fs::create_dir_all(&tmp).unwrap();
        let own = tmp.join("10000");
        own_folder(&own).unwrap();
        assert_eq!(
            fs::metadata(&own).unwrap().permissions().mode() & 0o7777,
            0o700
        );
        own_folder(&own).unwrap();
        // Another mode, a link to a good folder, or a file: refused, and the worker exits 2.
        let open = tmp.join("10001");
        fs::DirBuilder::new().mode(0o755).create(&open).unwrap();
        let e = own_folder(&open).unwrap_err();
        assert!(e.ends_with("mode 755"), "{e}");
        let link = tmp.join("10002");
        std::os::unix::fs::symlink(&own, &link).unwrap();
        let e = own_folder(&link).unwrap_err();
        assert!(
            e.contains("is not the worker's own folder of mode 0700: a link"),
            "{e}"
        );
        let file = tmp.join("10003");
        fs::write(&file, b"").unwrap();
        assert!(own_folder(&file).is_err());
        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn a_socket_fd_that_is_not_an_open_socket_is_refused() {
        let e = take_socket(1_000_000).unwrap_err();
        assert!(e.starts_with("--socket-fd 1000000 is not open"), "{e}");
        let file = fs::File::open(concat!(env!("CARGO_MANIFEST_DIR"), "/Cargo.toml")).unwrap();
        let fd = std::os::fd::AsRawFd::as_raw_fd(&file);
        assert_eq!(
            take_socket(fd).unwrap_err(),
            format!("--socket-fd {fd} is not a socket")
        );
    }
}
