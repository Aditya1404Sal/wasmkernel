// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Confinement on Linux. The supervisor (uid 0, with `CAP_SETUID` and `CAP_SETGID` only) starts
//! each worker and builder as a uid of its own (`drop_to`), with `PR_SET_PDEATHSIG` and
//! `no_new_privs`. The process then confines itself (`confine`), before it starts a thread:
//! landlock first (the ABI 4 file system rights and TCP bind and connect, all handled; the paths
//! of `Rules`; TCP connect to ports 80 and 443 only), then seccomp, which answers EPERM to the
//! calls that could leave the pod's uid, mount or namespace, load kernel code or reach other
//! processes, and to a socket of another family than unix, IPv4, IPv6 and netlink's route
//! protocol (landlock governs TCP only), and ENOSYS to `clone3`, so the C library falls back to
//! `clone`, whose namespace flags it refuses. A call of another ABI than the binary's kills the
//! process (so does i386's `socketcall` on x86_64); on x86_64 a second filter refuses the x32
//! numbers.

use std::collections::BTreeMap;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};

use landlock::{
    ABI, Access, AccessFs, AccessNet, BitFlags, CompatLevel, Compatible, NetPort, PathBeneath,
    PathFd, Ruleset, RulesetAttr, RulesetCreatedAttr, RulesetStatus,
};
use seccompiler::{
    BpfProgram, SeccompAction, SeccompCmpArgLen, SeccompCmpOp, SeccompCondition, SeccompFilter,
    SeccompRule, TargetArch, sock_filter,
};

use crate::bases;
use crate::config::ServerConfig;

/// The landlock ABI of TCP rules, which a confined pod needs.
pub const LANDLOCK_ABI: i32 = 4;
/// Lowers the landlock ABI that the kernel reports, for the refusal's test.
pub const TEST_ABI: &str = "WASMKERNEL_TEST_LANDLOCK_ABI";
const LANDLOCK_CREATE_RULESET_VERSION: u32 = 1;
/// The ports a confined process may connect to.
const PORTS: [u16; 2] = [80, 443];
/// `clone` flags of a new namespace: NEWTIME, NEWNS, NEWCGROUP, NEWUTS, NEWIPC, NEWUSER, NEWPID
/// and NEWNET.
const NAMESPACE_FLAGS: u64 = 0x7E02_0080;
/// The bit of an x32 call's number on x86_64.
const X32_BIT: u32 = 0x4000_0000;
/// The socket families a confined process may use. Netlink is for its route protocol only:
/// `getifaddrs` reads the host's addresses with it, which a sandbox's network refuses.
const SOCKET_FAMILIES: [libc::c_int; 4] = [
    libc::AF_UNIX,
    libc::AF_INET,
    libc::AF_INET6,
    libc::AF_NETLINK,
];

/// The kernel's landlock ABI, lowered by `WASMKERNEL_TEST_LANDLOCK_ABI`, or the error of the
/// version query.
fn landlock_abi() -> io::Result<i32> {
    // SAFETY: the version query takes no ruleset attributes, a size of 0 and the version flag.
    let found = unsafe {
        libc::syscall(
            libc::SYS_landlock_create_ruleset,
            std::ptr::null::<libc::c_void>(),
            0usize,
            LANDLOCK_CREATE_RULESET_VERSION,
        )
    };
    if found < 0 {
        return Err(io::Error::last_os_error());
    }
    let found = i32::try_from(found).unwrap_or(0);
    Ok(lowered(found, std::env::var(TEST_ABI).ok().as_deref()))
}

/// `found`, or the override when that is lower: an override can only make a start refuse.
fn lowered(found: i32, over: Option<&str>) -> i32 {
    over.and_then(|o| o.trim().parse().ok())
        .map_or(found, |o: i32| found.min(o))
}

/// The refusal of a kernel whose landlock ABI is below 4.
pub fn check_abi() -> Result<(), String> {
    abi_refusal(landlock_abi())
}

fn abi_refusal(abi: io::Result<i32>) -> Result<(), String> {
    match abi {
        Ok(n) if n < LANDLOCK_ABI => Err(format!("landlock ABI {n} is below {LANDLOCK_ABI}")),
        Ok(_) => Ok(()),
        Err(e) => {
            let why = match e.raw_os_error() {
                Some(libc::ENOSYS) => {
                    ": the kernel has no landlock, or the runtime's seccomp profile refuses the \
                     landlock calls"
                }
                Some(libc::EOPNOTSUPP) => ": landlock is not on in the kernel's lsm= list",
                _ => "",
            };
            Err(format!(
                "landlock's version query failed with {e}{why}; a confined pod needs landlock \
                 ABI {LANDLOCK_ABI}"
            ))
        }
    }
}

/// This process, or a child before its exec, as `uid` (and gid `uid`) with no other group, for
/// good: real, effective and saved ids. Async-signal-safe.
pub fn drop_to(uid: u32) -> io::Result<()> {
    // SAFETY: plain system calls on this process's credentials; no pointer is passed but null.
    unsafe {
        if libc::setgroups(0, std::ptr::null()) != 0
            || libc::setresgid(uid, uid, uid) != 0
            || libc::setresuid(uid, uid, uid) != 0
        {
            return Err(io::Error::last_os_error());
        }
    }
    Ok(())
}

/// In a child before its exec: SIGKILL when the thread that spawned it ends, and an end at once
/// if `parent` went before that was set. After `drop_to`, which clears the setting. Async-signal-
/// safe.
pub fn die_with(parent: u32) -> io::Result<()> {
    // SAFETY: prctl with integer arguments; getppid and _exit have no preconditions.
    unsafe {
        if libc::prctl(
            libc::PR_SET_PDEATHSIG,
            libc::SIGKILL as libc::c_ulong,
            0,
            0,
            0,
        ) != 0
        {
            return Err(io::Error::last_os_error());
        }
        if u32::try_from(libc::getppid()) != Ok(parent) {
            libc::_exit(1);
        }
    }
    Ok(())
}

/// No exec of this process or its children gains a privilege. Async-signal-safe.
pub fn no_new_privs() -> io::Result<()> {
    // SAFETY: prctl with integer arguments.
    match unsafe { libc::prctl(libc::PR_SET_NO_NEW_PRIVS, 1 as libc::c_ulong, 0, 0, 0) } {
        0 => Ok(()),
        _ => Err(io::Error::last_os_error()),
    }
}

/// What a confined process may reach.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Rules {
    /// Read and execute: the binary and the C library.
    pub read_exec: Vec<PathBuf>,
    /// Read only.
    pub read: Vec<PathBuf>,
    /// Read and write.
    pub write: Vec<PathBuf>,
    /// Empty folders may be removed beneath these: a builder's parent, so it removes its own.
    pub remove_dir: Vec<PathBuf>,
    /// Paths that must be there; the system's may not be, and are left out.
    pub needed: Vec<PathBuf>,
}

/// The system's paths of the lists, which a host may lack.
const SYSTEM_READ_EXEC: [&str; 4] = ["/lib", "/lib64", "/usr/lib", "/etc/ld.so.cache"];
const SYSTEM_READ: [&str; 9] = [
    "/etc/resolv.conf",
    "/etc/hosts",
    "/etc/nsswitch.conf",
    "/etc/gai.conf",
    "/dev/null",
    "/dev/urandom",
    "/proc/self",
    "/sys/devices/system/cpu",
    // Without it the library sets no map cap, silently.
    "/proc/sys/vm/max_map_count",
];

impl Rules {
    /// A worker's: its own folder read and write; the shared bases and kernel cache and the
    /// kernel sets read only. Nothing of `builds/` or `run/`.
    pub fn worker(cfg: &ServerConfig, own: &Path) -> io::Result<Rules> {
        Rules::with(cfg, own.to_path_buf(), Vec::new())
    }

    /// A builder's: the worker's lists, with its build folder `out` read and write instead, and
    /// the removal of that folder at its end.
    pub fn builder(cfg: &ServerConfig, out: &Path) -> io::Result<Rules> {
        let parent = out.parent().map(Path::to_path_buf);
        Rules::with(cfg, out.to_path_buf(), parent.into_iter().collect())
    }

    fn with(cfg: &ServerConfig, write: PathBuf, remove_dir: Vec<PathBuf>) -> io::Result<Rules> {
        let exe = fs::read_link("/proc/self/exe")?;
        let shared = bases::shared_dir(&cfg.state_dir);
        let mut read: Vec<PathBuf> = SYSTEM_READ.iter().map(PathBuf::from).collect();
        read.push(shared.clone());
        read.extend(cfg.kernel_sets.values().cloned());
        let mut needed = vec![exe.clone(), shared, write.clone()];
        needed.extend(cfg.kernel_sets.get(&cfg.kernel_set).cloned());
        needed.extend(remove_dir.iter().cloned());
        let mut read_exec = vec![exe];
        read_exec.extend(SYSTEM_READ_EXEC.iter().map(PathBuf::from));
        Ok(Rules {
            read_exec,
            read,
            write: vec![write],
            remove_dir,
            needed,
        })
    }
}

/// Confines this process by `rules`: landlock, then seccomp. Only while it has one thread, as
/// neither reaches a thread that runs already.
pub fn confine(rules: &Rules) -> Result<(), String> {
    let threads = fs::read_dir("/proc/self/task").map(Iterator::count);
    if !matches!(threads, Ok(1)) {
        return Err(format!(
            "confinement needs a process of one thread, not {threads:?}"
        ));
    }
    check_abi()?;
    landlock(rules).map_err(|e| format!("landlock: {e}"))?;
    for filter in filters().map_err(|e| format!("seccomp: {e}"))? {
        seccompiler::apply_filter(&filter).map_err(|e| format!("seccomp: {e}"))?;
    }
    Ok(())
}

fn landlock(rules: &Rules) -> Result<(), String> {
    let abi = ABI::V4;
    let read = AccessFs::ReadFile | AccessFs::ReadDir;
    let all = AccessFs::from_all(abi);
    let mut ruleset = Ruleset::default()
        .set_compatibility(CompatLevel::HardRequirement)
        .handle_access(all)
        .and_then(|r| r.handle_access(AccessNet::from_all(abi)))
        .and_then(|r| r.create())
        .map_err(|e| e.to_string())?;
    let lists: [(&[PathBuf], BitFlags<AccessFs>); 4] = [
        (&rules.read_exec, read | AccessFs::Execute),
        (&rules.read, read),
        (&rules.write, all & !AccessFs::Execute),
        (&rules.remove_dir, AccessFs::RemoveDir.into()),
    ];
    for (paths, access) in lists {
        for path in paths {
            let Ok(meta) = fs::metadata(path) else {
                if rules.needed.contains(path) {
                    return Err(format!("{} is not there", path.display()));
                }
                continue;
            };
            let access = match meta.is_dir() {
                true => access,
                false => access & AccessFs::from_file(abi),
            };
            let fd = PathFd::new(path).map_err(|e| e.to_string())?;
            ruleset = ruleset
                .add_rule(PathBeneath::new(fd, access))
                .map_err(|e| format!("{}: {e}", path.display()))?;
        }
    }
    for port in PORTS {
        ruleset = ruleset
            .add_rule(NetPort::new(port, AccessNet::ConnectTcp))
            .map_err(|e| e.to_string())?;
    }
    let status = ruleset.restrict_self().map_err(|e| e.to_string())?;
    match status.ruleset {
        RulesetStatus::FullyEnforced if status.no_new_privs => Ok(()),
        _ => Err(format!("not fully enforced: {status:?}")),
    }
}

fn arch() -> TargetArch {
    match cfg!(target_arch = "x86_64") {
        true => TargetArch::x86_64,
        false => TargetArch::aarch64,
    }
}

/// The calls a confined process may not make, by their numbers on this architecture.
fn refused() -> Vec<i64> {
    let mut calls = vec![
        libc::SYS_ptrace,
        libc::SYS_process_vm_readv,
        libc::SYS_process_vm_writev,
        libc::SYS_mount,
        libc::SYS_umount2,
        libc::SYS_pivot_root,
        libc::SYS_chroot,
        libc::SYS_unshare,
        libc::SYS_setns,
        libc::SYS_fsopen,
        libc::SYS_fsconfig,
        libc::SYS_fsmount,
        libc::SYS_fspick,
        libc::SYS_move_mount,
        libc::SYS_open_tree,
        libc::SYS_mount_setattr,
        libc::SYS_kexec_load,
        libc::SYS_kexec_file_load,
        libc::SYS_init_module,
        libc::SYS_finit_module,
        libc::SYS_delete_module,
        libc::SYS_bpf,
        libc::SYS_perf_event_open,
        libc::SYS_keyctl,
        libc::SYS_add_key,
        libc::SYS_request_key,
        libc::SYS_userfaultfd,
        libc::SYS_io_uring_setup,
        libc::SYS_io_uring_enter,
        libc::SYS_io_uring_register,
        libc::SYS_swapon,
        libc::SYS_swapoff,
        libc::SYS_reboot,
        libc::SYS_settimeofday,
        libc::SYS_clock_settime,
        libc::SYS_acct,
        libc::SYS_quotactl,
        libc::SYS_syslog,
        libc::SYS_setuid,
        libc::SYS_setgid,
        libc::SYS_setreuid,
        libc::SYS_setregid,
        libc::SYS_setresuid,
        libc::SYS_setresgid,
        libc::SYS_setgroups,
        libc::SYS_personality,
        libc::SYS_mknodat,
        libc::SYS_open_by_handle_at,
        libc::SYS_name_to_handle_at,
        libc::SYS_fanotify_init,
    ];
    calls.extend(OLD_CALLS);
    calls
}

/// The calls of x86_64's older table; aarch64 has mknodat only.
#[cfg(target_arch = "x86_64")]
const OLD_CALLS: [i64; 1] = [libc::SYS_mknod];
#[cfg(not(target_arch = "x86_64"))]
const OLD_CALLS: [i64; 0] = [];

/// The filters, in the order they are installed: the refusals (EPERM), `clone3` (ENOSYS), and
/// on x86_64 the x32 numbers (EPERM). A call of another ABI kills the process in the first two.
fn filters() -> Result<Vec<BpfProgram>, String> {
    let (arch, e) = (arch(), |e: seccompiler::BackendError| e.to_string());
    let mut rules: BTreeMap<i64, Vec<SeccompRule>> =
        refused().into_iter().map(|n| (n, Vec::new())).collect();
    let mut namespaces = Vec::new();
    for bit in (0..64)
        .map(|b| 1u64 << b)
        .filter(|b| NAMESPACE_FLAGS & b != 0)
    {
        let flag =
            SeccompCondition::new(0, SeccompCmpArgLen::Dword, SeccompCmpOp::MaskedEq(bit), bit);
        namespaces.push(SeccompRule::new(vec![flag.map_err(e)?]).map_err(e)?);
    }
    rules.insert(libc::SYS_clone, namespaces);
    for call in [libc::SYS_socket, libc::SYS_socketpair] {
        rules.insert(call, socket_rules().map_err(e)?);
    }
    let errno = |n: i32| SeccompAction::Errno(n as u32);
    let refusals = SeccompFilter::new(rules, SeccompAction::Allow, errno(libc::EPERM), arch);
    let clone3 = BTreeMap::from([(libc::SYS_clone3, Vec::new())]);
    let clone3 = SeccompFilter::new(clone3, SeccompAction::Allow, errno(libc::ENOSYS), arch);
    let mut filters = Vec::new();
    for filter in [refusals, clone3] {
        let program: BpfProgram = filter.map_err(e)?.try_into().map_err(e)?;
        filters.push(program);
    }
    if arch == TargetArch::x86_64 {
        filters.push(x32_filter());
    }
    Ok(filters)
}

/// The match of a `socket` or `socketpair` of another family than `SOCKET_FAMILIES`, or of
/// netlink with another protocol than its route protocol.
fn socket_rules() -> Result<Vec<SeccompRule>, seccompiler::BackendError> {
    let arg = |index, op, value: libc::c_int| {
        SeccompCondition::new(index, SeccompCmpArgLen::Dword, op, value as u64)
    };
    let other = SOCKET_FAMILIES
        .iter()
        .map(|family| arg(0, SeccompCmpOp::Ne, *family))
        .collect::<Result<Vec<_>, _>>()?;
    let netlink = vec![
        arg(0, SeccompCmpOp::Eq, libc::AF_NETLINK)?,
        arg(2, SeccompCmpOp::Ne, libc::NETLINK_ROUTE)?,
    ];
    Ok(vec![SeccompRule::new(other)?, SeccompRule::new(netlink)?])
}

/// EPERM for any call whose number has the x32 bit.
fn x32_filter() -> BpfProgram {
    let op = |code: u32, jt, jf, k| sock_filter {
        code: code as u16,
        jt,
        jf,
        k,
    };
    vec![
        op(libc::BPF_LD | libc::BPF_W | libc::BPF_ABS, 0, 0, 0),
        op(libc::BPF_JMP | libc::BPF_JSET | libc::BPF_K, 0, 1, X32_BIT),
        op(
            libc::BPF_RET | libc::BPF_K,
            0,
            0,
            libc::SECCOMP_RET_ERRNO | libc::EPERM as u32,
        ),
        op(libc::BPF_RET | libc::BPF_K, 0, 0, libc::SECCOMP_RET_ALLOW),
    ]
}

#[cfg(test)]
mod tests {
    use super::*;

    const AUDIT_ARCH_X86_64: u32 = 0xC000_003E;
    const AUDIT_ARCH_AARCH64: u32 = 0xC000_00B7;

    #[test]
    fn a_failed_version_query_names_its_errno() {
        let refused = |errno| abi_refusal(Err(io::Error::from_raw_os_error(errno))).unwrap_err();
        let nosys = refused(libc::ENOSYS);
        assert!(nosys.contains("(os error 38)"), "{nosys}");
        assert!(nosys.contains("seccomp profile"), "{nosys}");
        let off = refused(libc::EOPNOTSUPP);
        assert!(
            off.contains("(os error 95)") && off.contains("lsm="),
            "{off}"
        );
        let perm = refused(libc::EPERM);
        assert!(perm.contains("(os error 1)"), "{perm}");
        assert_eq!(abi_refusal(Ok(3)).unwrap_err(), "landlock ABI 3 is below 4");
        assert_eq!(abi_refusal(Ok(4)), Ok(()));
    }

    #[test]
    fn an_override_only_lowers_the_abi() {
        assert_eq!(lowered(6, None), 6);
        assert_eq!(lowered(6, Some("3")), 3);
        assert_eq!(lowered(6, Some("9")), 6);
        assert_eq!(lowered(0, Some("9")), 0);
        assert_eq!(lowered(6, Some("x")), 6);
    }

    #[test]
    fn a_call_of_another_abi_is_killed_before_any_rule() {
        let arch = arch();
        let audit = match arch {
            TargetArch::x86_64 => AUDIT_ARCH_X86_64,
            _ => AUDIT_ARCH_AARCH64,
        };
        let kill = libc::SECCOMP_RET_KILL_PROCESS;
        let check = [
            (libc::BPF_LD | libc::BPF_W | libc::BPF_ABS, 0, 0, 4),
            (libc::BPF_JMP | libc::BPF_JEQ | libc::BPF_K, 1, 0, audit),
            (libc::BPF_RET | libc::BPF_K, 0, 0, kill),
        ];
        let filters = filters().unwrap();
        assert_eq!(
            filters.len(),
            if cfg!(target_arch = "x86_64") { 3 } else { 2 }
        );
        for program in &filters[..2] {
            let first: Vec<(u32, u8, u8, u32)> = program[..3]
                .iter()
                .map(|i| (u32::from(i.code), i.jt, i.jf, i.k))
                .collect();
            assert_eq!(first, check);
        }
        // The x32 filter: the number's bit 30 is EPERM, anything else passes on.
        let x32: Vec<(u32, u32)> = x32_filter()
            .iter()
            .map(|i| (u32::from(i.code), i.k))
            .collect();
        assert_eq!(
            x32,
            [
                (0x20, 0),
                (0x45, 0x4000_0000),
                (0x06, 0x0005_0001),
                (0x06, 0x7fff_0000)
            ]
        );
    }

    #[test]
    fn the_refusals_cover_the_named_calls_and_the_namespace_flags() {
        let calls = refused();
        for n in [
            libc::SYS_ptrace,
            libc::SYS_unshare,
            libc::SYS_setresuid,
            libc::SYS_io_uring_setup,
        ] {
            assert!(calls.contains(&n), "{n}");
        }
        assert!(!calls.contains(&libc::SYS_clone) && !calls.contains(&libc::SYS_clone3));
        let flags = [
            libc::CLONE_NEWNS,
            libc::CLONE_NEWCGROUP,
            libc::CLONE_NEWUTS,
            libc::CLONE_NEWIPC,
            libc::CLONE_NEWUSER,
            libc::CLONE_NEWPID,
            libc::CLONE_NEWNET,
            0x80,
        ];
        assert_eq!(flags.iter().fold(0, |a, f| a | *f as u64), NAMESPACE_FLAGS);
    }
}
