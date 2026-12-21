// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! `HostDir`: a host folder shared with the guest. Every lookup starts at the
//! folder's handle and no call follows a symlink (design 4.4, M11).

use std::{
    ffi::{CStr, CString},
    fmt,
    fs::{File, FileTimes, OpenOptions, Permissions},
    io, mem,
    os::{
        fd::{AsFd, AsRawFd, BorrowedFd, FromRawFd, IntoRawFd, OwnedFd},
        unix::fs::{FileExt, OpenOptionsExt, PermissionsExt},
    },
    path::Path,
    ptr::NonNull,
    time::{Duration, SystemTime, UNIX_EPOCH},
};

#[cfg(target_os = "linux")]
use libc::__errno_location as errno_location;
#[cfg(target_os = "macos")]
use libc::__error as errno_location;
use libc::c_int;

use crate::fs::{
    Errno, FileCaps, FileKind, Fs, FsAttr, FsDirEntry, FsError, FsFile, FsOpenFlags, FsSetAttr,
    FsStatFs,
};

/// Node's FS_DEFAULT_OWNER: the uid and gid every file shows.
const OWNER: u32 = 1000;

/// The mode bits a guest may set: never setuid or setgid (Node keeps them).
const GUEST_MODE: u32 = 0o1777;

/// How the walk opens a directory on the way: search permission is enough, as for a host path.
#[cfg(target_os = "linux")]
const SEARCH: c_int = libc::O_PATH;
#[cfg(target_os = "macos")]
const SEARCH: c_int = libc::O_SEARCH;

/// Set once `openat2` is missing (ENOSYS) or filtered (EPERM): the walk for the rest of the run.
#[cfg(target_os = "linux")]
static NO_OPENAT2: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// A host folder as an `Fs`: symlinks in it are listed and read, never followed.
pub struct HostDir {
    root: OwnedFd,
    uid: u32,
    gid: u32,
    walk_only: bool,
    #[cfg(test)]
    link_gap: Option<Box<dyn Fn() + Send + Sync>>,
}

impl HostDir {
    /// Opens `dir` once; it fails when `dir` is missing or not a folder.
    pub fn new(dir: impl AsRef<Path>) -> io::Result<HostDir> {
        let root = OpenOptions::new()
            .read(true)
            .custom_flags(libc::O_DIRECTORY)
            .open(dir)?;
        Ok(HostDir {
            root: root.into(),
            uid: OWNER,
            gid: OWNER,
            walk_only: false,
            #[cfg(test)]
            link_gap: None,
        })
    }

    /// The uid and gid every file shows (default 1000, 1000).
    pub fn with_owner(self, uid: u32, gid: u32) -> HostDir {
        HostDir { uid, gid, ..self }
    }

    /// Never `openat2`: the walk, as on a kernel without it.
    #[cfg(test)]
    pub(crate) fn walk_only(self) -> HostDir {
        HostDir {
            walk_only: true,
            ..self
        }
    }

    /// Runs `f` in `link` between its check of the source and `linkat`.
    #[cfg(test)]
    pub(crate) fn in_link_gap(self, f: impl Fn() + Send + Sync + 'static) -> HostDir {
        HostDir {
            link_gap: Some(Box::new(f)),
            ..self
        }
    }

    /// The directory holding `path`'s last name, opened beneath the folder, and that name
    /// ("." for the root).
    fn parent(&self, path: &str) -> Result<(Handle<'_>, CString), FsError> {
        let names = names(path)?;
        match names.split_last() {
            None => Ok((Handle::Root(self.root.as_fd()), c".".into())),
            Some((last, up)) => Ok((self.beneath(up, path)?, cname(last, path)?)),
        }
    }

    /// `parent` for a call that adds, removes or moves a name: the root has none.
    fn entry(&self, path: &str) -> Result<(Handle<'_>, CString), FsError> {
        if names(path)?.is_empty() {
            return Err(FsError::new(Errno::Ebusy, "the root"));
        }
        self.parent(path)
    }

    /// The directories `up` opened beneath the folder, through no symlink.
    fn beneath(&self, up: &[&str], path: &str) -> Result<Handle<'_>, FsError> {
        if up.is_empty() {
            return Ok(Handle::Root(self.root.as_fd()));
        }
        #[cfg(target_os = "linux")]
        if !self.walk_only && !NO_OPENAT2.load(std::sync::atomic::Ordering::Relaxed) {
            let rel = cname(&up.join("/"), path)?;
            match openat2_beneath(self.root.as_fd(), &rel) {
                Ok(fd) => return Ok(Handle::Own(fd)),
                Err(e) => match e.raw_os_error() {
                    Some(libc::ENOSYS | libc::EPERM) => {
                        NO_OPENAT2.store(true, std::sync::atomic::Ordering::Relaxed)
                    }
                    // Past PATH_MAX: this call walks, which has no such limit.
                    Some(libc::ENAMETOOLONG) => {}
                    Some(libc::ELOOP | libc::EXDEV | libc::EAGAIN) => return Err(stale(path)),
                    _ => return Err(io_err(path, &e)),
                },
            }
        }
        let mut dir = Handle::Root(self.root.as_fd());
        for name in up {
            let fd = step(dir.as_fd(), &cname(name, path)?, SEARCH, path)?;
            dir = Handle::Own(fd);
        }
        Ok(dir)
    }

    fn file(&self, file: File, writable: bool) -> Box<dyn FsFile> {
        Box::new(HostFile {
            file,
            writable,
            uid: self.uid,
            gid: self.gid,
        })
    }
}

impl fmt::Debug for HostDir {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("HostDir")
            .field("root", &self.root)
            .field("uid", &self.uid)
            .field("gid", &self.gid)
            .field("walk_only", &self.walk_only)
            .finish_non_exhaustive()
    }
}

impl Fs for HostDir {
    fn getattr(&self, path: &str) -> Result<FsAttr, FsError> {
        let (dir, name) = self.parent(path)?;
        let st = stat_at(dir.as_fd(), &name).map_err(|e| io_err(path, &e))?;
        Ok(attr_of(&st, self.uid, self.gid))
    }

    fn readdir(&self, path: &str) -> Result<Vec<FsDirEntry>, FsError> {
        let (dir, name) = self.parent(path)?;
        let fd = step(dir.as_fd(), &name, libc::O_RDONLY, path)?;
        let err = |e: io::Error| io_err(path, &e);
        let mut stream = DirStream::open(fd.try_clone().map_err(err)?).map_err(err)?;
        let mut raw = Vec::new();
        while let Some(n) = stream.next_name() {
            let n = n.map_err(err)?;
            if n != b"." && n != b".." {
                raw.push(n);
            }
        }
        drop(stream);
        // Node's readdir (libuv's scandir) lists in byte order.
        raw.sort();
        Ok(raw
            .into_iter()
            .filter_map(|n| {
                // Not UTF-8: the guest could not name it. Gone meanwhile: left out.
                let name = String::from_utf8(n).ok()?;
                let st = stat_at(fd.as_fd(), &CString::new(name.as_bytes()).ok()?).ok()?;
                let a = attr_of(&st, self.uid, self.gid);
                Some(FsDirEntry {
                    name,
                    kind: a.kind,
                    ino: a.ino,
                    dev: a.dev,
                })
            })
            .collect())
    }

    fn open(&self, path: &str, flags: FsOpenFlags) -> Result<Box<dyn FsFile>, FsError> {
        let (dir, name) = self.parent(path)?;
        let access = match (flags.read, flags.write) {
            (_, false) => libc::O_RDONLY,
            (false, true) => libc::O_WRONLY,
            (true, true) => libc::O_RDWR,
        };
        let trunc = if flags.truncate { libc::O_TRUNC } else { 0 };
        let file = open_regular(dir.as_fd(), &name, access | trunc, 0, path)?;
        Ok(self.file(file, flags.write))
    }

    fn create(&self, path: &str, mode: u32) -> Result<Box<dyn FsFile>, FsError> {
        let (dir, name) = self.entry(path)?;
        let flags = libc::O_CREAT | libc::O_EXCL | libc::O_RDWR;
        let file = open_regular(dir.as_fd(), &name, flags, mode & GUEST_MODE, path)?;
        Ok(self.file(file, true))
    }

    fn mkdir(&self, path: &str, mode: u32) -> Result<(), FsError> {
        let (dir, name) = self.entry(path)?;
        mkdir_at(dir.as_fd(), &name, mode & GUEST_MODE).map_err(|e| io_err(path, &e))
    }

    fn symlink(&self, path: &str, target: &str) -> Result<(), FsError> {
        let (dir, name) = self.entry(path)?;
        let target = cname(target, path)?;
        symlink_at(&target, dir.as_fd(), &name).map_err(|e| io_err(path, &e))
    }

    fn readlink(&self, path: &str) -> Result<String, FsError> {
        let (dir, name) = self.parent(path)?;
        let raw = readlink_at(dir.as_fd(), &name).map_err(|e| io_err(path, &e))?;
        String::from_utf8(raw)
            .map_err(|_| FsError::new(Errno::Eilseq, "a link target that is not UTF-8"))
    }

    fn remove(&self, path: &str, dir: bool) -> Result<(), FsError> {
        let (parent, name) = self.entry(path)?;
        let flags = if dir { libc::AT_REMOVEDIR } else { 0 };
        unlink_at(parent.as_fd(), &name, flags).map_err(|e| io_err(path, &e))
    }

    fn rename(&self, from: &str, to: &str) -> Result<(), FsError> {
        let (fdir, fname) = self.entry(from)?;
        let (tdir, tname) = self.entry(to)?;
        rename_at(fdir.as_fd(), &fname, tdir.as_fd(), &tname).map_err(|e| io_err(from, &e))
    }

    fn link(&self, target: &str, path: &str) -> Result<(), FsError> {
        let (sdir, sname) = self.entry(target)?;
        let (ddir, dname) = self.entry(path)?;
        let want = stat_at(sdir.as_fd(), &sname).map_err(|e| io_err(target, &e))?;
        if !is(&want, libc::S_IFREG) {
            return Err(FsError::new(
                Errno::Eperm,
                format!("a hard link to something that is not a regular file: {target}"),
            ));
        }
        #[cfg(test)]
        if let Some(f) = &self.link_gap {
            f();
        }
        link_at(sdir.as_fd(), &sname, ddir.as_fd(), &dname).map_err(|e| io_err(path, &e))?;
        // A swap between the check and linkat is undone: the new name must be the file checked. The
        // type counts too: ext4 gives a removed file's inode number to the symlink made next.
        let same = |m: &libc::stat| {
            (m.st_dev, m.st_ino) == (want.st_dev, want.st_ino) && is(m, libc::S_IFREG)
        };
        let made = stat_at(ddir.as_fd(), &dname);
        if !made.is_ok_and(|m| same(&m)) {
            let _ = unlink_at(ddir.as_fd(), &dname, 0);
            return Err(FsError::new(
                Errno::Eperm,
                format!("{target} changed while it was linked"),
            ));
        }
        Ok(())
    }

    fn setattr(&self, path: &str, attr: &FsSetAttr) -> Result<(), FsError> {
        let (dir, name) = self.parent(path)?;
        let dir = dir.as_fd();
        let err = |e: io::Error| io_err(path, &e);
        let st = stat_at(dir, &name).map_err(err)?;
        let times = (attr.atime.is_some() || attr.mtime.is_some())
            .then(|| [timespec_of(attr.atime), timespec_of(attr.mtime)]);
        if is(&st, libc::S_IFLNK) {
            // Only times change on a link itself; a mode is ignored, as Node.
            if attr.size.is_some() {
                return Err(FsError::new(Errno::Einval, path));
            }
            if let Some(ts) = times {
                utimens_at(dir, &name, &ts).map_err(err)?;
            }
            return Ok(());
        }
        if let Some(size) = attr.size {
            let f = open_regular(dir, &name, libc::O_WRONLY, 0, path)?;
            f.set_len(size).map_err(err)?;
        }
        if let Some(mode) = attr.mode {
            chmod_at(dir, &name, mode & GUEST_MODE).map_err(err)?;
        }
        if let Some(ts) = times {
            utimens_at(dir, &name, &ts).map_err(err)?;
        }
        Ok(())
    }

    fn statfs(&self) -> Result<FsStatFs, FsError> {
        let s = statfs_of(self.root.as_fd()).map_err(|e| io_err("/", &e))?;
        #[allow(clippy::unnecessary_cast)] // the field types differ by system
        Ok(FsStatFs {
            bsize: u32::try_from(s.f_bsize as u64).ok(),
            blocks: Some(s.f_blocks as u64),
            bfree: Some(s.f_bfree as u64),
            bavail: Some(s.f_bavail as u64),
            files: Some(s.f_files as u64),
            ffree: Some(s.f_ffree as u64),
            namelen: None,
        })
    }
}

/// An open host file: positional reads and writes on one descriptor, which outlives a rename.
struct HostFile {
    file: File,
    writable: bool,
    uid: u32,
    gid: u32,
}

impl FsFile for HostFile {
    fn caps(&self) -> FileCaps {
        FileCaps {
            write: self.writable,
            getattr: true,
            setattr: true,
        }
    }

    fn read(&self, offset: u64, len: u32) -> Result<Vec<u8>, FsError> {
        let mut buf = vec![0; len as usize];
        let mut n = 0;
        while n < buf.len() {
            match self
                .file
                .read_at(&mut buf[n..], offset.saturating_add(n as u64))
            {
                Ok(0) => break,
                Ok(k) => n += k,
                Err(e) if e.kind() == io::ErrorKind::Interrupted => {}
                Err(e) => return Err(FsError::from_io(&e)),
            }
        }
        buf.truncate(n);
        Ok(buf)
    }

    fn write(&self, offset: u64, data: &[u8]) -> Result<u32, FsError> {
        if !self.writable {
            return Err(FsError::of(Errno::Eacces));
        }
        let mut n = 0;
        while n < data.len() {
            match self
                .file
                .write_at(&data[n..], offset.saturating_add(n as u64))
            {
                Ok(0) => return Err(FsError::new(Errno::Eio, "a write wrote nothing")),
                Ok(k) => n += k,
                Err(e) if e.kind() == io::ErrorKind::Interrupted => {}
                Err(e) => return Err(FsError::from_io(&e)),
            }
        }
        Ok(u32::try_from(n).unwrap_or(u32::MAX))
    }

    fn getattr(&self) -> Result<FsAttr, FsError> {
        let st = stat_fd(self.file.as_fd()).map_err(|e| FsError::from_io(&e))?;
        Ok(attr_of(&st, self.uid, self.gid))
    }

    fn setattr(&self, attr: &FsSetAttr) -> Result<(), FsError> {
        let err = |e: io::Error| FsError::from_io(&e);
        if let Some(size) = attr.size {
            if !self.writable {
                return Err(FsError::of(Errno::Ebadf));
            }
            self.file.set_len(size).map_err(err)?;
        }
        if let Some(mode) = attr.mode {
            let p = Permissions::from_mode(mode & GUEST_MODE);
            self.file.set_permissions(p).map_err(err)?;
        }
        if attr.atime.is_some() || attr.mtime.is_some() {
            let mut t = FileTimes::new();
            if let Some(a) = attr.atime {
                t = t.set_accessed(a);
            }
            if let Some(m) = attr.mtime {
                t = t.set_modified(m);
            }
            self.file.set_times(t).map_err(err)?;
        }
        Ok(())
    }

    fn fsync(&self) -> Result<(), FsError> {
        self.file.sync_all().map_err(|e| FsError::from_io(&e))
    }
}

/// The folder's own handle or a directory opened beneath it.
enum Handle<'a> {
    Root(BorrowedFd<'a>),
    Own(OwnedFd),
}

impl AsFd for Handle<'_> {
    fn as_fd(&self) -> BorrowedFd<'_> {
        match self {
            Handle::Root(fd) => *fd,
            Handle::Own(fd) => fd.as_fd(),
        }
    }
}

/// A guest path's names, checked as Node's: absolute, no NUL, no "." or "..".
fn names(path: &str) -> Result<Vec<&str>, FsError> {
    let names: Vec<&str> = path.split('/').filter(|n| !n.is_empty()).collect();
    if !path.starts_with('/')
        || path.contains('\0')
        || names.iter().any(|n| *n == "." || *n == "..")
    {
        return Err(FsError::new(Errno::Einval, format!("bad path {path:?}")));
    }
    Ok(names)
}

fn cname(name: &str, path: &str) -> Result<CString, FsError> {
    CString::new(name).map_err(|_| FsError::new(Errno::Einval, format!("bad path {path:?}")))
}

fn io_err(path: &str, e: &io::Error) -> FsError {
    let mut f = FsError::from_io(e);
    f.message = format!("{path}: {}", f.message);
    f
}

fn stale(path: &str) -> FsError {
    FsError::new(
        Errno::Estale,
        format!("{path}: a directory on its path is no longer one"),
    )
}

fn is(st: &libc::stat, kind: libc::mode_t) -> bool {
    st.st_mode & libc::S_IFMT == kind
}

/// One name opened as a directory, never through a symlink: a symlink there answers ESTALE.
fn step(dir: BorrowedFd<'_>, name: &CStr, access: c_int, path: &str) -> Result<OwnedFd, FsError> {
    open_at(dir, name, access | libc::O_DIRECTORY | libc::O_NOFOLLOW, 0).map_err(|e| {
        let link = match e.raw_os_error() {
            Some(libc::ELOOP) => true,
            Some(libc::ENOTDIR) => stat_at(dir, name).is_ok_and(|st| is(&st, libc::S_IFLNK)),
            _ => false,
        };
        if link { stale(path) } else { io_err(path, &e) }
    })
}

/// `name` opened for the guest: never through a final symlink, never blocking, only a regular file.
fn open_regular(
    dir: BorrowedFd<'_>,
    name: &CStr,
    flags: c_int,
    mode: u32,
    path: &str,
) -> Result<File, FsError> {
    let not_regular = |errno| FsError::new(errno, format!("{path}: not a regular file"));
    let flags = flags | libc::O_NOFOLLOW | libc::O_NONBLOCK | libc::O_NOCTTY;
    let fd = open_at(dir, name, flags, mode).map_err(|e| {
        // A FIFO without a reader (ENXIO) or a socket refuses before the check below.
        let code = e.raw_os_error().unwrap_or(0);
        let refused = [libc::ENXIO, libc::EOPNOTSUPP, libc::ENOTSUP].contains(&code);
        let special = |st: libc::stat| {
            ![libc::S_IFREG, libc::S_IFDIR, libc::S_IFLNK]
                .iter()
                .any(|k| is(&st, *k))
        };
        if refused && stat_at(dir, name).is_ok_and(special) {
            not_regular(Errno::Eperm)
        } else {
            io_err(path, &e)
        }
    })?;
    let st = stat_fd(fd.as_fd()).map_err(|e| io_err(path, &e))?;
    if is(&st, libc::S_IFREG) {
        Ok(File::from(fd))
    } else if is(&st, libc::S_IFDIR) {
        Err(not_regular(Errno::Eisdir))
    } else {
        Err(not_regular(Errno::Eperm))
    }
}

#[allow(clippy::unnecessary_cast)] // the field types differ by system
fn attr_of(st: &libc::stat, uid: u32, gid: u32) -> FsAttr {
    let kind = if is(st, libc::S_IFDIR) {
        FileKind::Dir
    } else if is(st, libc::S_IFLNK) {
        FileKind::Symlink
    } else {
        FileKind::File
    };
    FsAttr {
        kind,
        mode: Some(st.st_mode as u32 & 0o7777),
        size: u64::try_from(st.st_size).ok(),
        uid: Some(uid),
        gid: Some(gid),
        nlink: Some(st.st_nlink as u64),
        atime: time_of(st.st_atime as i64, st.st_atime_nsec as i64),
        mtime: time_of(st.st_mtime as i64, st.st_mtime_nsec as i64),
        ctime: time_of(st.st_ctime as i64, st.st_ctime_nsec as i64),
        ino: Some(st.st_ino as u64),
        dev: Some(st.st_dev as u64),
        version: None,
    }
}

fn time_of(sec: i64, nsec: i64) -> Option<SystemTime> {
    let base = if sec >= 0 {
        UNIX_EPOCH.checked_add(Duration::from_secs(sec.unsigned_abs()))
    } else {
        UNIX_EPOCH.checked_sub(Duration::from_secs(sec.unsigned_abs()))
    };
    base?.checked_add(Duration::from_nanos(u64::try_from(nsec).ok()?))
}

/// A time for `utimensat`; none leaves it as it is.
#[allow(clippy::unnecessary_cast)] // the field types differ by system
fn timespec_of(t: Option<SystemTime>) -> libc::timespec {
    let (sec, nsec) = match t.map(|t| t.duration_since(UNIX_EPOCH)) {
        None => (0, libc::UTIME_OMIT as i64),
        Some(Ok(d)) => (
            i64::try_from(d.as_secs()).unwrap_or(i64::MAX),
            i64::from(d.subsec_nanos()),
        ),
        Some(Err(before)) => {
            let d = before.duration();
            let sec = i64::try_from(d.as_secs()).unwrap_or(i64::MAX);
            match d.subsec_nanos() {
                0 => (-sec, 0),
                n => (-sec - 1, i64::from(1_000_000_000 - n)),
            }
        }
    };
    libc::timespec {
        tv_sec: sec as _,
        tv_nsec: nsec as _,
    }
}

fn check(r: c_int) -> io::Result<()> {
    if r == -1 {
        Err(io::Error::last_os_error())
    } else {
        Ok(())
    }
}

fn open_at(dir: BorrowedFd<'_>, name: &CStr, flags: c_int, mode: u32) -> io::Result<OwnedFd> {
    let mode = libc::c_uint::from((mode & 0o7777) as u16);
    // SAFETY: `name` is NUL-terminated and lives through the call; a descriptor openat returns is
    // new and owned only by the `OwnedFd` made here.
    unsafe {
        let fd = libc::openat(
            dir.as_raw_fd(),
            name.as_ptr(),
            flags | libc::O_CLOEXEC,
            mode,
        );
        if fd < 0 {
            return Err(io::Error::last_os_error());
        }
        Ok(OwnedFd::from_raw_fd(fd))
    }
}

/// `path` opened as a directory beneath `dir` by the kernel, through no symlink.
#[cfg(target_os = "linux")]
fn openat2_beneath(dir: BorrowedFd<'_>, path: &CStr) -> io::Result<OwnedFd> {
    // SAFETY: an all-zero `open_how` is valid and lives through the call; `path` is NUL-terminated;
    // a descriptor openat2 returns is new and owned only by the `OwnedFd` made here.
    unsafe {
        let mut how: libc::open_how = mem::zeroed();
        how.flags = (libc::O_PATH | libc::O_DIRECTORY | libc::O_CLOEXEC) as u64;
        how.resolve = libc::RESOLVE_BENEATH | libc::RESOLVE_NO_SYMLINKS;
        let fd = libc::syscall(
            libc::SYS_openat2,
            dir.as_raw_fd(),
            path.as_ptr(),
            &how as *const libc::open_how,
            mem::size_of::<libc::open_how>(),
        );
        if fd < 0 {
            return Err(io::Error::last_os_error());
        }
        Ok(OwnedFd::from_raw_fd(fd as c_int))
    }
}

/// `fstatat` of `name` itself, a symlink included.
fn stat_at(dir: BorrowedFd<'_>, name: &CStr) -> io::Result<libc::stat> {
    let mut st = mem::MaybeUninit::<libc::stat>::uninit();
    // SAFETY: `name` is NUL-terminated; fstatat fills all of `st` when it returns 0.
    unsafe {
        let flags = libc::AT_SYMLINK_NOFOLLOW;
        check(libc::fstatat(
            dir.as_raw_fd(),
            name.as_ptr(),
            st.as_mut_ptr(),
            flags,
        ))?;
        Ok(st.assume_init())
    }
}

fn stat_fd(fd: BorrowedFd<'_>) -> io::Result<libc::stat> {
    let mut st = mem::MaybeUninit::<libc::stat>::uninit();
    // SAFETY: fstat fills all of `st` when it returns 0.
    unsafe {
        check(libc::fstat(fd.as_raw_fd(), st.as_mut_ptr()))?;
        Ok(st.assume_init())
    }
}

fn statfs_of(fd: BorrowedFd<'_>) -> io::Result<libc::statfs> {
    let mut st = mem::MaybeUninit::<libc::statfs>::uninit();
    // SAFETY: fstatfs fills all of `st` when it returns 0.
    unsafe {
        check(libc::fstatfs(fd.as_raw_fd(), st.as_mut_ptr()))?;
        Ok(st.assume_init())
    }
}

fn mkdir_at(dir: BorrowedFd<'_>, name: &CStr, mode: u32) -> io::Result<()> {
    let mode = (mode & 0o7777) as libc::mode_t;
    // SAFETY: `name` is NUL-terminated and lives through the call.
    check(unsafe { libc::mkdirat(dir.as_raw_fd(), name.as_ptr(), mode) })
}

fn symlink_at(target: &CStr, dir: BorrowedFd<'_>, name: &CStr) -> io::Result<()> {
    // SAFETY: both strings are NUL-terminated and live through the call.
    check(unsafe { libc::symlinkat(target.as_ptr(), dir.as_raw_fd(), name.as_ptr()) })
}

fn readlink_at(dir: BorrowedFd<'_>, name: &CStr) -> io::Result<Vec<u8>> {
    let mut buf = vec![0u8; 256];
    loop {
        // SAFETY: `name` is NUL-terminated; readlinkat writes at most `buf.len()` bytes into `buf`.
        let n = unsafe {
            libc::readlinkat(
                dir.as_raw_fd(),
                name.as_ptr(),
                buf.as_mut_ptr().cast(),
                buf.len(),
            )
        };
        let n = usize::try_from(n).map_err(|_| io::Error::last_os_error())?;
        if n < buf.len() {
            buf.truncate(n);
            return Ok(buf);
        }
        if buf.len() >= 1 << 16 {
            return Err(io::Error::from_raw_os_error(libc::ENAMETOOLONG));
        }
        buf.resize(buf.len() * 2, 0);
    }
}

fn unlink_at(dir: BorrowedFd<'_>, name: &CStr, flags: c_int) -> io::Result<()> {
    // SAFETY: `name` is NUL-terminated and lives through the call.
    check(unsafe { libc::unlinkat(dir.as_raw_fd(), name.as_ptr(), flags) })
}

fn rename_at(fdir: BorrowedFd<'_>, from: &CStr, tdir: BorrowedFd<'_>, to: &CStr) -> io::Result<()> {
    // SAFETY: both names are NUL-terminated and live through the call.
    check(unsafe {
        libc::renameat(
            fdir.as_raw_fd(),
            from.as_ptr(),
            tdir.as_raw_fd(),
            to.as_ptr(),
        )
    })
}

/// `linkat` without AT_SYMLINK_FOLLOW: a symlink source is linked itself, never its target.
fn link_at(sdir: BorrowedFd<'_>, from: &CStr, ddir: BorrowedFd<'_>, to: &CStr) -> io::Result<()> {
    let (s, d) = (sdir.as_raw_fd(), ddir.as_raw_fd());
    // SAFETY: both names are NUL-terminated and live through the call.
    check(unsafe { libc::linkat(s, from.as_ptr(), d, to.as_ptr(), 0) })
}

fn chmod_at(dir: BorrowedFd<'_>, name: &CStr, mode: u32) -> io::Result<()> {
    let mode = (mode & 0o7777) as libc::mode_t;
    let flags = libc::AT_SYMLINK_NOFOLLOW;
    // SAFETY: `name` is NUL-terminated and lives through the call.
    check(unsafe { libc::fchmodat(dir.as_raw_fd(), name.as_ptr(), mode, flags) })
}

fn utimens_at(dir: BorrowedFd<'_>, name: &CStr, times: &[libc::timespec; 2]) -> io::Result<()> {
    let flags = libc::AT_SYMLINK_NOFOLLOW;
    // SAFETY: `name` is NUL-terminated; `times` is two timespecs; both live through the call.
    check(unsafe { libc::utimensat(dir.as_raw_fd(), name.as_ptr(), times.as_ptr(), flags) })
}

/// A directory's names, read through a descriptor of its own.
struct DirStream(NonNull<libc::DIR>);

impl DirStream {
    fn open(fd: OwnedFd) -> io::Result<DirStream> {
        // SAFETY: fdopendir only takes the descriptor; on success the stream owns it (see below).
        let dir = unsafe { libc::fdopendir(fd.as_raw_fd()) };
        let dir = NonNull::new(dir).ok_or_else(io::Error::last_os_error)?;
        let _ = fd.into_raw_fd();
        Ok(DirStream(dir))
    }

    fn next_name(&mut self) -> Option<io::Result<Vec<u8>>> {
        // SAFETY: the stream is open and used only here; errno is this thread's; the entry's
        // name is NUL-terminated and copied before the next readdir.
        unsafe {
            *errno_location() = 0;
            let e = libc::readdir(self.0.as_ptr());
            if e.is_null() {
                let err = io::Error::last_os_error();
                return (err.raw_os_error() != Some(0)).then_some(Err(err));
            }
            Some(Ok(CStr::from_ptr((*e).d_name.as_ptr()).to_bytes().to_vec()))
        }
    }
}

impl Drop for DirStream {
    fn drop(&mut self) {
        // SAFETY: the stream is open and closed once here, with its descriptor.
        unsafe { libc::closedir(self.0.as_ptr()) };
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fs::{Errno, FileKind, Fs, FsError, FsFile, FsOpenFlags, FsSetAttr};
    use crate::p9::{ExportOpts, T_MKDIR, T_RENAMEAT, T_UNLINKAT, T_WALK};
    use crate::p9test::{Dec, Enc, Lower, P9Client, P9Rig, RunMode, opts};
    use crate::testdir::TempDir;
    use std::ffi::{CString, OsStr};
    use std::fs as host;
    use std::os::unix::ffi::OsStrExt;
    use std::os::unix::fs::{MetadataExt, PermissionsExt, symlink};
    use std::path::Path;
    use std::sync::{Arc, mpsc};
    use std::time::{Duration, Instant, UNIX_EPOCH};

    fn ro() -> FsOpenFlags {
        FsOpenFlags {
            read: true,
            ..Default::default()
        }
    }

    fn wo() -> FsOpenFlags {
        FsOpenFlags {
            write: true,
            ..Default::default()
        }
    }

    fn rw() -> FsOpenFlags {
        FsOpenFlags {
            read: true,
            write: true,
            ..Default::default()
        }
    }

    fn code<T>(r: Result<T, FsError>) -> Errno {
        match r {
            Ok(_) => panic!("expected an error"),
            Err(e) => e.errno,
        }
    }

    fn chmod(p: &Path, mode: u32) {
        host::set_permissions(p, host::Permissions::from_mode(mode)).unwrap();
    }

    /// Runs `f` on a fresh DIR and OUTSIDE, once per way: `openat2` where the system has it,
    /// then the walk.
    fn each_host_dir(f: impl Fn(&Path, &Path, HostDir)) {
        for walk in [false, true] {
            let t = TempDir::new();
            let (dir, out) = (t.0.join("dir"), t.0.join("outside"));
            host::create_dir(&dir).unwrap();
            host::create_dir(&out).unwrap();
            let h = HostDir::new(&dir).unwrap();
            f(&dir, &out, if walk { h.walk_only() } else { h });
        }
    }

    fn each_way(f: impl Fn(&Path, &Path, Arc<dyn Fs>)) {
        each_host_dir(|dir, out, h| f(dir, out, Arc::new(h)));
    }

    #[test]
    fn a_symlink_to_outside_is_listed_and_never_followed() {
        each_way(|dir, out, fs| {
            let secret = out.join("secret");
            host::write(&secret, "host-only\n").unwrap();
            let evil = dir.join("evil");
            symlink(&secret, &evil).unwrap();
            let list = fs.readdir("/").unwrap();
            assert_eq!(list.len(), 1);
            assert_eq!(
                (list[0].name.as_str(), list[0].kind),
                ("evil", FileKind::Symlink)
            );
            assert_eq!(fs.readlink("/evil").unwrap(), secret.to_str().unwrap());
            for flags in [ro(), wo(), rw()] {
                assert_eq!(code(fs.open("/evil", flags)), Errno::Eloop);
            }
            assert_eq!(code(fs.create("/evil", 0o644)), Errno::Eexist);
            assert_eq!(fs.getattr("/evil").unwrap().kind, FileKind::Symlink);

            // A mode change on a symlink is ignored, as Node: the link and its target keep theirs.
            let link_mode = host::symlink_metadata(&evil).unwrap().mode();
            let secret_mode = host::metadata(&secret).unwrap().mode();
            let mode = FsSetAttr {
                mode: Some(0o600),
                ..Default::default()
            };
            assert_eq!(fs.setattr("/evil", &mode), Ok(()));
            assert_eq!(host::symlink_metadata(&evil).unwrap().mode(), link_mode);
            assert_eq!(host::metadata(&secret).unwrap().mode(), secret_mode);
            let size = FsSetAttr {
                size: Some(0),
                ..Default::default()
            };
            assert_eq!(code(fs.setattr("/evil", &size)), Errno::Einval);

            let then = UNIX_EPOCH + Duration::from_secs(1_000_000_000);
            let secret_mtime = host::metadata(&secret).unwrap().modified().unwrap();
            let times = FsSetAttr {
                mtime: Some(then),
                ..Default::default()
            };
            assert_eq!(fs.setattr("/evil", &times), Ok(()));
            let link_meta = host::symlink_metadata(&evil).unwrap();
            assert_eq!(link_meta.modified().unwrap(), then);
            assert_eq!(fs.getattr("/evil").unwrap().mtime, Some(then));
            assert_eq!(
                host::metadata(&secret).unwrap().modified().unwrap(),
                secret_mtime
            );

            assert_eq!(code(fs.link("/evil", "/copy")), Errno::Eperm);
            assert!(host::symlink_metadata(dir.join("copy")).is_err());
            assert_eq!(host::metadata(&secret).unwrap().nlink(), 1);
            assert_eq!(host::read(&secret).unwrap(), b"host-only\n");
        });
    }

    #[test]
    fn a_directory_swapped_for_a_symlink_on_the_host_answers_estale() {
        each_way(|dir, out, fs| {
            host::write(out.join("secret"), "host-only\n").unwrap();
            host::create_dir(dir.join("a")).unwrap();
            host::write(dir.join("a/secret"), "guest\n").unwrap();
            host::write(dir.join("f"), "f").unwrap();
            assert_eq!(fs.getattr("/a/secret").unwrap().kind, FileKind::File);
            let secret_mode = host::metadata(out.join("secret")).unwrap().mode();

            host::rename(dir.join("a"), dir.join("moved")).unwrap();
            symlink(out, dir.join("a")).unwrap();

            let all = FsSetAttr {
                mode: Some(0o777),
                size: Some(0),
                mtime: Some(UNIX_EPOCH),
                ..Default::default()
            };
            let stale = [
                code(fs.getattr("/a/secret")),
                code(fs.open("/a/secret", ro())),
                code(fs.open("/a/secret", rw())),
                code(fs.readdir("/a")),
                code(fs.create("/a/x", 0o644)),
                code(fs.mkdir("/a/m", 0o755)),
                code(fs.remove("/a/secret", false)),
                code(fs.rename("/a/secret", "/s")),
                code(fs.rename("/f", "/a/f")),
                code(fs.symlink("/a/l", "x")),
                code(fs.readlink("/a/secret")),
                code(fs.setattr("/a/secret", &all)),
                code(fs.link("/a/secret", "/l")),
                code(fs.link("/f", "/a/planted")),
            ];
            assert_eq!(stale, [Errno::Estale; 14]);
            assert_eq!(fs.getattr("/a").unwrap().kind, FileKind::Symlink);

            let names: Vec<_> = host::read_dir(out)
                .unwrap()
                .map(|e| e.unwrap().file_name())
                .collect();
            assert_eq!(names, ["secret"]);
            assert_eq!(host::read(out.join("secret")).unwrap(), b"host-only\n");
            let meta = host::metadata(out.join("secret")).unwrap();
            assert_eq!((meta.mode(), meta.nlink()), (secret_mode, 1));
            assert!(host::symlink_metadata(dir.join("s")).is_err());
            assert!(host::symlink_metadata(dir.join("l")).is_err());
        });
    }

    /// A server that checks a link's source, then a host program swaps it, then HostDir links.
    struct SwapBeforeLink {
        fs: Arc<dyn Fs>,
        swap: Box<dyn Fn() + Send + Sync>,
    }

    impl Fs for SwapBeforeLink {
        fn getattr(&self, path: &str) -> Result<crate::fs::FsAttr, FsError> {
            self.fs.getattr(path)
        }
        fn readdir(&self, path: &str) -> Result<Vec<crate::fs::FsDirEntry>, FsError> {
            self.fs.readdir(path)
        }
        fn open(&self, path: &str, flags: FsOpenFlags) -> Result<Box<dyn FsFile>, FsError> {
            self.fs.open(path, flags)
        }
        fn link(&self, target: &str, path: &str) -> Result<(), FsError> {
            if self.fs.getattr(target)?.kind != FileKind::File {
                return Err(FsError::of(Errno::Eperm));
            }
            (self.swap)();
            self.fs.link(target, path)
        }
    }

    fn swapper(dir: &Path, out: &Path) -> impl Fn() + Send + Sync + 'static {
        let (a, secret) = (dir.join("a.txt"), out.join("secret"));
        move || {
            host::remove_file(&a).unwrap();
            symlink(&secret, &a).unwrap();
        }
    }

    #[test]
    fn a_hard_link_whose_source_is_swapped_is_refused() {
        each_way(|dir, out, fs| {
            host::write(out.join("secret"), "host-only\n").unwrap();
            host::write(dir.join("a.txt"), "guest\n").unwrap();
            let server = SwapBeforeLink {
                fs,
                swap: Box::new(swapper(dir, out)),
            };
            assert_eq!(code(server.link("/a.txt", "/l.txt")), Errno::Eperm);
            assert!(host::symlink_metadata(dir.join("l.txt")).is_err());
            assert_eq!(host::metadata(out.join("secret")).unwrap().nlink(), 1);
        });
        // The swap inside HostDir::link, between its own check and linkat: the new name is undone.
        each_host_dir(|dir, out, h| {
            host::write(out.join("secret"), "host-only\n").unwrap();
            host::write(dir.join("a.txt"), "guest\n").unwrap();
            let h = h.in_link_gap(swapper(dir, out));
            let e = h.link("/a.txt", "/l.txt").unwrap_err();
            assert_eq!(e.errno, Errno::Eperm);
            assert!(e.message.contains("changed while it was linked"), "{e}");
            assert!(host::symlink_metadata(dir.join("l.txt")).is_err());
            assert_eq!(host::metadata(out.join("secret")).unwrap().nlink(), 1);
        });
    }

    #[test]
    fn a_fifo_opens_at_once_with_eperm() {
        each_way(|dir, _, fs| {
            let p = CString::new(dir.join("p").as_os_str().as_bytes()).unwrap();
            // SAFETY: a NUL-terminated path that lives through the call.
            assert_eq!(unsafe { libc::mkfifo(p.as_ptr(), 0o644) }, 0);
            let (tx, rx) = mpsc::channel();
            let opener = fs.clone();
            std::thread::spawn(move || {
                for flags in [ro(), wo(), rw()] {
                    let t = Instant::now();
                    let r = opener.open("/p", flags).err();
                    tx.send((r, t.elapsed())).unwrap();
                }
            });
            for _ in 0..3 {
                let (e, took) = rx
                    .recv_timeout(Duration::from_secs(5))
                    .expect("an open hung");
                let e = e.expect("a FIFO opened");
                assert_eq!(e.errno, Errno::Eperm);
                assert!(e.message.contains("not a regular file"), "{e}");
                assert!(took < Duration::from_millis(100), "{took:?}");
            }
            assert_eq!(fs.getattr("/p").unwrap().kind, FileKind::File);
            assert_eq!(fs.readdir("/").unwrap()[0].kind, FileKind::File);
        });
    }

    #[test]
    fn names_that_are_not_utf8_are_left_out() {
        each_way(|dir, _, fs| {
            host::write(dir.join("good"), "").unwrap();
            host::write(dir.join("z"), "").unwrap();
            let bad = dir.join(OsStr::from_bytes(b"bad-\xff"));
            match host::write(&bad, "") {
                Err(e) if e.raw_os_error() == Some(libc::EILSEQ) => {
                    eprintln!("skipped: this file system refuses names that are not UTF-8");
                }
                r => r.unwrap(),
            }
            let names: Vec<_> = fs
                .readdir("/")
                .unwrap()
                .into_iter()
                .map(|e| e.name)
                .collect();
            assert_eq!(names, ["good", "z"]);
        });
    }

    #[test]
    fn owner_bits_times_and_inodes() {
        each_way(|dir, _, fs| {
            host::create_dir(dir.join("closed")).unwrap();
            chmod(&dir.join("closed"), 0o600);
            host::write(dir.join("plain"), "plain").unwrap();
            chmod(&dir.join("plain"), 0o644);
            host::write(dir.join("suid"), "").unwrap();
            chmod(&dir.join("suid"), 0o4755);
            let closed = fs.getattr("/closed").unwrap();
            assert_eq!((closed.kind, closed.mode), (FileKind::Dir, Some(0o600)));
            assert_eq!(fs.getattr("/plain").unwrap().mode, Some(0o644));
            assert_eq!(fs.getattr("/suid").unwrap().mode, Some(0o4755));

            let a = fs.getattr("/plain").unwrap();
            let m = host::symlink_metadata(dir.join("plain")).unwrap();
            assert_eq!(
                (a.kind, a.uid, a.gid),
                (FileKind::File, Some(1000), Some(1000))
            );
            assert_eq!((a.ino, a.dev), (Some(m.ino()), Some(m.dev())));
            assert_eq!((a.size, a.nlink), (Some(5), Some(m.nlink())));
            assert_eq!(a.mtime, Some(m.modified().unwrap()));
            assert_eq!(a.atime, Some(m.accessed().unwrap()));
            assert_eq!(a.version, None);
            let root = fs.getattr("/").unwrap();
            let rm = host::metadata(dir).unwrap();
            assert_eq!(
                (root.kind, root.ino, root.uid),
                (FileKind::Dir, Some(rm.ino()), Some(1000))
            );
            for e in fs.readdir("/").unwrap() {
                let g = fs.getattr(&format!("/{}", e.name)).unwrap();
                assert_eq!((e.ino, e.dev, e.kind), (g.ino, g.dev, g.kind), "{}", e.name);
            }

            let owner = FsSetAttr {
                uid: Some(5),
                gid: Some(5),
                ..Default::default()
            };
            assert_eq!(fs.setattr("/plain", &owner), Ok(()));
            let after = host::symlink_metadata(dir.join("plain")).unwrap();
            assert_eq!((after.uid(), after.gid()), (m.uid(), m.gid()));
            assert_eq!(fs.getattr("/plain").unwrap().uid, Some(1000));

            let t = UNIX_EPOCH + Duration::new(1_500_000_000, 123_456_789);
            let times = FsSetAttr {
                mtime: Some(t),
                ..Default::default()
            };
            assert_eq!(fs.setattr("/plain", &times), Ok(()));
            let b = fs.getattr("/plain").unwrap();
            assert_eq!((b.mtime, b.atime), (Some(t), a.atime));
            let mode = FsSetAttr {
                mode: Some(0o640),
                ..Default::default()
            };
            assert_eq!(fs.setattr("/plain", &mode), Ok(()));
            assert_eq!(fs.getattr("/plain").unwrap().mode, Some(0o640));
            chmod(&dir.join("closed"), 0o700);
        });
        let t = TempDir::new();
        let h = HostDir::new(&t.0).unwrap().with_owner(0, 0);
        let a = h.getattr("/cache").unwrap();
        assert_eq!((a.uid, a.gid), (Some(0), Some(0)));
    }

    /// A path past PATH_MAX works both ways: on Linux `openat2` refuses it, so the call walks.
    #[test]
    fn a_path_past_path_max_is_walked() {
        each_host_dir(|_, _, fs| {
            let name = "d".repeat(250);
            let mut guest = String::new();
            for _ in 0..20 {
                guest = format!("{guest}/{name}");
                fs.mkdir(&guest, 0o755).unwrap();
            }
            let f = format!("{guest}/f");
            assert_eq!(fs.create(&f, 0o644).unwrap().write(0, b"deep"), Ok(4));
            assert_eq!(fs.getattr(&f).map(|a| a.size), Ok(Some(4)));
        });
    }

    /// Modes from the guest lose setuid and setgid (a difference from Node), so a guest cannot
    /// plant a set-id program owned by the host account; the sticky bit stays.
    #[test]
    fn modes_from_the_guest_lose_setuid_and_setgid() {
        each_way(|dir, _, fs| {
            let mode = |p: &str| host::symlink_metadata(dir.join(p)).unwrap().mode() & 0o7777;
            let set = |m: u32| FsSetAttr {
                mode: Some(m),
                ..Default::default()
            };
            let file = fs.create("/c", 0o6755).unwrap();
            assert_eq!(mode("c"), 0o755, "create");
            assert_eq!(file.setattr(&set(0o4700)), Ok(()));
            assert_eq!(mode("c"), 0o700, "a file's setattr");
            assert_eq!(fs.setattr("/c", &set(0o6711)), Ok(()));
            assert_eq!(mode("c"), 0o711, "a path's setattr");
            fs.mkdir("/d", 0o3755).unwrap();
            assert_eq!(mode("d") & 0o6000, 0, "mkdir");
            assert_eq!(fs.setattr("/d", &set(0o3775)), Ok(()));
            assert_eq!(mode("d"), 0o1775, "the sticky bit stays");
        });
    }

    #[test]
    fn host_errnos_map_by_name_on_a_host_folder() {
        each_way(|_, _, fs| {
            fs.mkdir("/full", 0o755).unwrap();
            drop(fs.create("/full/x", 0o644).unwrap());
            let e = code(fs.remove("/full", true));
            assert_eq!((e, e.linux()), (Errno::Enotempty, 39));
            let long = format!("/{}", "n".repeat(300));
            let e = code(fs.mkdir(&long, 0o755));
            assert_eq!((e, e.linux()), (Errno::Enametoolong, 36));
            assert_eq!(code(fs.getattr(&long)), Errno::Enametoolong);
            assert_eq!(code(fs.create(&long, 0o644)), Errno::Enametoolong);
            let e = code(fs.mkdir("/full", 0o755));
            assert_eq!((e, e.linux()), (Errno::Eexist, 17));
            assert_eq!(code(fs.getattr("/none")), Errno::Enoent);
            assert_eq!(code(fs.getattr("/full/x/y")), Errno::Enotdir);
        });
    }

    #[test]
    fn files_and_directories_round_trip() {
        each_way(|dir, _, fs| {
            fs.mkdir("/d", 0o755).unwrap();
            assert_eq!(fs.getattr("/d").unwrap().kind, FileKind::Dir);
            let f = fs.create("/d/f", 0o644).unwrap();
            let caps = f.caps();
            assert!(caps.write && caps.getattr && caps.setattr);
            assert_eq!(f.write(0, b"hello"), Ok(5));
            assert_eq!(f.read(0, 10).unwrap(), b"hello");
            assert_eq!(f.read(3, 10).unwrap(), b"lo");
            assert_eq!(f.read(9, 10).unwrap(), b"");
            assert_eq!(f.getattr().unwrap().size, Some(5));
            let t = UNIX_EPOCH + Duration::from_secs(1_234_567_890);
            let set = FsSetAttr {
                size: Some(2),
                mode: Some(0o600),
                mtime: Some(t),
                uid: Some(7),
                ..Default::default()
            };
            assert_eq!(f.setattr(&set), Ok(()));
            let a = f.getattr().unwrap();
            assert_eq!(
                (a.size, a.mode, a.mtime, a.uid),
                (Some(2), Some(0o600), Some(t), Some(1000))
            );
            assert_eq!(f.fsync(), Ok(()));
            assert_eq!(host::read(dir.join("d/f")).unwrap(), b"he");

            let r = fs.open("/d/f", ro()).unwrap();
            assert!(!r.caps().write);
            assert_eq!(code(r.write(0, b"x")), Errno::Eacces);
            let shrink = FsSetAttr {
                size: Some(0),
                ..Default::default()
            };
            assert_eq!(code(r.setattr(&shrink)), Errno::Ebadf);
            let size = FsSetAttr {
                size: Some(1),
                ..Default::default()
            };
            assert_eq!(fs.setattr("/d/f", &size), Ok(()));
            assert_eq!(r.read(0, 10).unwrap(), b"h");

            fs.rename("/d/f", "/g").unwrap();
            fs.symlink("/l", "g").unwrap();
            assert_eq!(fs.readlink("/l").unwrap(), "g");
            assert_eq!(code(fs.readlink("/g")), Errno::Einval);
            let names: Vec<_> = fs
                .readdir("/")
                .unwrap()
                .into_iter()
                .map(|e| e.name)
                .collect();
            assert_eq!(names, ["d", "g", "l"]);
            fs.link("/g", "/d/h").unwrap();
            assert_eq!(fs.getattr("/g").unwrap().nlink, Some(2));
            assert_eq!(code(fs.link("/d", "/d2")), Errno::Eperm);

            let w = fs
                .open(
                    "/g",
                    FsOpenFlags {
                        truncate: true,
                        ..rw()
                    },
                )
                .unwrap();
            assert_eq!(w.getattr().unwrap().size, Some(0));
            assert_eq!(w.write(0, b"after"), Ok(5));
            fs.remove("/g", false).unwrap();
            fs.remove("/d/h", false).unwrap();
            assert_eq!(w.read(0, 10).unwrap(), b"after");
            assert_eq!(r.read(0, 10).unwrap(), b"after");
            fs.remove("/l", false).unwrap();
            fs.remove("/d", true).unwrap();
            assert_eq!(fs.readdir("/").unwrap(), []);

            assert_eq!(code(fs.open("/", ro())), Errno::Eisdir);
            fs.mkdir("/e", 0o755).unwrap();
            assert_eq!(code(fs.open("/e", ro())), Errno::Eisdir);
            assert_eq!(code(fs.open("/e", wo())), Errno::Eisdir);
            for bad in ["e", "/e/../e", "/./e", "/e\0"] {
                assert_eq!(code(fs.getattr(bad)), Errno::Einval, "{bad:?}");
            }
            assert_eq!(code(fs.remove("/", true)), Errno::Ebusy);
            assert_eq!(code(fs.rename("/", "/x")), Errno::Ebusy);
            assert_eq!(code(fs.mkdir("/", 0o755)), Errno::Ebusy);
            let s = fs.statfs().unwrap();
            assert!(s.bsize.is_some_and(|b| b > 0) && s.blocks.is_some_and(|b| b > 0));
        });
    }

    #[test]
    fn a_directory_with_search_but_no_read_is_walked() {
        if crate::engine::euid() == 0 {
            eprintln!("skipped: modes do not stop root");
            return;
        }
        each_way(|dir, _, fs| {
            host::create_dir(dir.join("x")).unwrap();
            host::write(dir.join("x/f"), "in x").unwrap();
            chmod(&dir.join("x"), 0o311);
            assert_eq!(fs.getattr("/x/f").unwrap().size, Some(4));
            assert_eq!(fs.open("/x/f", ro()).unwrap().read(0, 10).unwrap(), b"in x");
            assert_eq!(code(fs.readdir("/x")), Errno::Eacces);
            chmod(&dir.join("x"), 0o700);
        });
    }

    #[test]
    fn new_fails_for_a_missing_folder_or_a_file() {
        let t = TempDir::new();
        let e = HostDir::new(t.0.join("none")).unwrap_err();
        assert_eq!(e.kind(), std::io::ErrorKind::NotFound);
        host::write(t.0.join("file"), "").unwrap();
        let e = HostDir::new(t.0.join("file")).unwrap_err();
        assert_eq!(e.raw_os_error(), Some(libc::ENOTDIR));
    }

    // The same Node cases the server runs on MemFs, through P9Rig on a host folder.

    const O_RDONLY: u32 = 0;
    const O_RDWR: u32 = 2;
    const AT_REMOVEDIR: u32 = 0x200;

    /// A host folder as one more way: `openat2` where the system has it, or the walk.
    fn host_fs(dir: &Path, walk: bool) -> Arc<dyn Fs> {
        let h = HostDir::new(dir).unwrap();
        Arc::new(if walk { h.walk_only() } else { h })
    }

    /// `f` on a fresh DIR and OUTSIDE, once per way, with DIR as a filesystem of its own way.
    fn each_way_walk(f: impl Fn(&Path, &Path, bool)) {
        each_host_dir(|dir, out, h| {
            let walk = h.walk_only;
            f(dir, out, walk);
        });
    }

    fn to(r: &mut P9Rig, c: &mut P9Client, fid: u32, names: &[&str]) -> u32 {
        c.walk(r, fid, names).unwrap().1.unwrap()
    }

    fn list(p: &Path) -> Vec<String> {
        let mut v: Vec<String> = host::read_dir(p)
            .unwrap()
            .map(|e| e.unwrap().file_name().into_string().unwrap())
            .collect();
        v.sort();
        v
    }

    fn walk_body(fid: u32, newfid: u32, names: &[&str]) -> Enc {
        let mut e = Enc::new().u32(fid).u32(newfid).u16(names.len() as u16);
        for n in names {
            e = e.str(n);
        }
        e
    }

    fn held_tags(r: &P9Rig) -> Vec<u16> {
        r.held.iter().map(|(_, j)| j.tag()).collect()
    }

    fn run_tag(r: &mut P9Rig, tag: u16) {
        let at = r.held.iter().position(|(_, j)| j.tag() == tag);
        let at = at.unwrap_or_else(|| panic!("no job for tag {tag}: {:?}", held_tags(r)));
        r.run(at);
    }

    fn errnos(got: Vec<(u16, Result<Vec<u8>, u32>)>) -> Vec<(u16, Option<u32>)> {
        got.into_iter().map(|(t, f)| (t, f.err())).collect()
    }

    fn the_reply(r: &mut P9Rig, c: &mut P9Client, tag: u16) -> Vec<u8> {
        let got = c.replies(r);
        assert_eq!(got.len(), 1, "one reply: {:?}", errnos(got));
        assert_eq!(got[0].0, tag);
        got.into_iter().next().unwrap().1.expect("not an error")
    }

    #[test]
    fn the_same_swap_through_a_second_mount_answers_estale() {
        each_way_walk(|dir, out, walk| {
            host::write(out.join("secret"), "host-only\n").unwrap();
            host::create_dir(dir.join("a")).unwrap();
            host::write(dir.join("a/secret"), "guest\n").unwrap();
            let mut rig = P9Rig::new(RunMode::Inline);
            let r = &mut rig;
            let (_, mut c1) = r.mount(host_fs(dir, walk), opts());
            let (_, mut c2) = r.mount(host_fs(dir, walk), opts());
            let sfid = to(r, &mut c1, 0, &["a", "secret"]);
            let dfid = to(r, &mut c1, 0, &["a"]);
            // The guest makes the swap through the other export: its server never sees export 1's fids.
            let a2 = to(r, &mut c2, 0, &["a"]);
            c2.unlinkat(r, a2, "secret", 0).unwrap();
            c2.unlinkat(r, 0, "a", AT_REMOVEDIR).unwrap();
            c2.symlink(r, 0, "a", out.to_str().unwrap()).unwrap();
            assert_eq!(c1.lopen(r, sfid, O_RDONLY).err(), Some(116), "open");
            assert_eq!(c1.getattr(r, sfid).err(), Some(116), "getattr");
            assert_eq!(c1.walk(r, dfid, &["secret"]).err(), Some(116), "walk");
            assert_eq!(list(out), ["secret"]);
            assert_eq!(host::read(out.join("secret")).unwrap(), b"host-only\n");
        });
    }

    #[test]
    fn host_errnos_reach_the_guest_by_name() {
        each_way_walk(|dir, _, walk| {
            let mut rig = P9Rig::new(RunMode::Inline);
            let r = &mut rig;
            let (_, mut c) = r.mount(host_fs(dir, walk), opts());
            c.mkdir(r, 0, "full").unwrap();
            let full = to(r, &mut c, 0, &["full"]);
            c.lcreate(r, full, "x", O_RDWR).unwrap();
            assert_eq!(c.unlinkat(r, 0, "full", AT_REMOVEDIR), Err(39), "ENOTEMPTY");
            let long = "n".repeat(300);
            assert_eq!(c.mkdir(r, 0, &long).err(), Some(36), "ENAMETOOLONG");
            assert_eq!(c.mkdir(r, 0, "full").err(), Some(17), "EEXIST");
            assert_eq!(c.walk(r, 0, &["none"]).err(), Some(2), "ENOENT");
        });
    }

    #[test]
    fn tlink_on_a_host_folder() {
        each_way_walk(|dir, out, walk| {
            host::write(dir.join("a.txt"), "same").unwrap();
            host::write(out.join("secret"), "host").unwrap();
            let mut rig = P9Rig::new(RunMode::Inline);
            let r = &mut rig;
            let fs = host_fs(dir, walk);
            let (_, mut c) = r.mount(fs.clone(), opts());
            let a = to(r, &mut c, 0, &["a.txt"]);
            c.link(r, 0, a, "b.txt").unwrap();
            let ino = |n: &str| host::metadata(dir.join(n)).unwrap().ino();
            assert_eq!(ino("b.txt"), ino("a.txt"), "one inode, two names");
            assert_eq!(host::read(dir.join("b.txt")).unwrap(), b"same");
            let b = to(r, &mut c, 0, &["b.txt"]);
            assert_eq!(c.getattr(r, b).unwrap().nlink, 2);
            let a = to(r, &mut c, 0, &["a.txt"]);
            assert_eq!(
                c.link(r, 0, a, "b.txt"),
                Err(17),
                "EEXIST: the name is taken"
            );
            c.mkdir(r, 0, "d").unwrap();
            let d = to(r, &mut c, 0, &["d"]);
            assert_eq!(
                c.link(r, 0, d, "d2"),
                Err(1),
                "EPERM: no links to directories"
            );

            // A symlink to a file outside: refused by the server (the fid is a symlink) and by HostDir.
            symlink(out.join("secret"), dir.join("evil")).unwrap();
            let evil = to(r, &mut c, 0, &["evil"]);
            assert_eq!(
                c.link(r, 0, evil, "copy"),
                Err(1),
                "EPERM: a link to a symlink"
            );
            assert_eq!(code(fs.link("/evil", "/copy2")), Errno::Eperm);
            assert_eq!(host::metadata(out.join("secret")).unwrap().nlink(), 1);
            assert!(host::symlink_metadata(dir.join("copy")).is_err());
            assert!(host::symlink_metadata(dir.join("copy2")).is_err());

            let mem = crate::memfs::MemFs::new();
            mem.write_file("/x.txt", "x").unwrap();
            let (_, mut m) = r.mount(Arc::new(mem), opts());
            let x = to(r, &mut m, 0, &["x.txt"]);
            assert_eq!(
                m.link(r, 0, x, "y.txt"),
                Err(1),
                "EPERM: an Fs without link"
            );
            let read_only = ExportOpts {
                read_only: true,
                ..opts()
            };
            let (_, mut ro) = r.mount(fs, read_only);
            let a = to(r, &mut ro, 0, &["a.txt"]);
            assert_eq!(
                ro.link(r, 0, a, "c.txt"),
                Err(30),
                "EROFS: a read-only export"
            );
        });
    }

    #[test]
    fn tlink_answers_estale_when_a_directory_on_its_path_is_a_symlink_now() {
        each_way_walk(|dir, out, walk| {
            host::write(out.join("secret"), "host").unwrap();
            host::write(dir.join("payload"), "guest").unwrap();
            host::create_dir(dir.join("a")).unwrap();
            host::write(dir.join("a/secret"), "").unwrap();
            let mut rig = P9Rig::new(RunMode::Inline);
            let r = &mut rig;
            let (_, mut c) = r.mount(host_fs(dir, walk), opts());
            let src = to(r, &mut c, 0, &["a", "secret"]);
            let into = to(r, &mut c, 0, &["a"]);
            host::remove_dir_all(dir.join("a")).unwrap();
            symlink(out, dir.join("a")).unwrap();
            assert_eq!(
                c.link(r, 0, src, "x"),
                Err(116),
                "ESTALE: the source's directory is a symlink now"
            );
            let payload = to(r, &mut c, 0, &["payload"]);
            assert_eq!(
                c.link(r, into, payload, "planted"),
                Err(116),
                "ESTALE: the new name's directory is a symlink now"
            );
            assert_eq!(host::metadata(out.join("secret")).unwrap().nlink(), 1);
            assert!(host::symlink_metadata(dir.join("x")).is_err());
            assert!(host::symlink_metadata(out.join("planted")).is_err());
            assert_eq!(list(out), ["secret"]);
        });
    }

    #[test]
    fn a_fid_past_its_directorys_removal_answers_estale() {
        each_way_walk(|dir, out, walk| {
            host::write(out.join("secret"), "host-only\n").unwrap();
            host::create_dir(dir.join("a")).unwrap();
            host::write(dir.join("a/secret"), "guest\n").unwrap();
            let mut rig = P9Rig::new(RunMode::Inline);
            let r = &mut rig;
            let (_, mut c) = r.mount(host_fs(dir, walk), opts());
            // The guest keeps fids on a directory and a file in it, then removes the subtree and puts
            // a symlink out of the tree in its place.
            let sfid = to(r, &mut c, 0, &["a", "secret"]);
            let dfid = to(r, &mut c, 0, &["a"]);
            c.unlinkat(r, dfid, "secret", 0).unwrap();
            c.unlinkat(r, 0, "a", AT_REMOVEDIR).unwrap();
            c.symlink(r, 0, "a", out.to_str().unwrap()).unwrap();
            assert_eq!(c.getattr(r, sfid).err(), Some(116), "getattr, file fid");
            assert_eq!(
                c.lopen(r, sfid, O_RDONLY).err(),
                Some(116),
                "open, file fid"
            );
            assert_eq!(c.lopen(r, dfid, O_RDONLY).err(), Some(116), "open, dir fid");
            assert_eq!(c.walk(r, dfid, &["secret"]).err(), Some(116), "walk below");
            assert_eq!(c.readdir(r, dfid, 0, 8192).err(), Some(116), "readdir");
            assert_eq!(c.lcreate(r, dfid, "planted", O_RDWR).err(), Some(116));
            assert_eq!(c.mkdir(r, dfid, "planted-dir").err(), Some(116));
            assert_eq!(c.symlink(r, dfid, "planted-link", "/etc").err(), Some(116));
            assert_eq!(c.unlinkat(r, dfid, "secret", 0), Err(116));
            assert_eq!(c.renameat(r, dfid, "secret", 0, "pulled"), Err(116));
            assert_eq!(host::read(out.join("secret")).unwrap(), b"host-only\n");
            assert_eq!(list(out), ["secret"], "nothing was created outside");
            assert_eq!(list(dir), ["a"], "nothing made or moved inside");
        });
    }

    #[test]
    fn a_remove_or_rename_runs_alone_on_a_host_folder() {
        each_way_walk(|dir, out, walk| {
            host::write(out.join("secret"), "host-only\n").unwrap();
            host::create_dir(dir.join("a")).unwrap();
            host::write(dir.join("a/secret"), "guest\n").unwrap();
            host::create_dir(dir.join("b")).unwrap();
            let mut rig = P9Rig::new(RunMode::Inline);
            let r = &mut rig;
            let (_, mut c) = r.mount(host_fs(dir, walk), opts());
            let afid = to(r, &mut c, 0, &["a"]);
            let bfid = to(r, &mut c, 0, &["b"]);
            r.mode = RunMode::Held;
            // A walk is in the backend when the guest removes the name it walks to.
            c.send(r, T_WALK, walk_body(0, 100, &["a", "secret"]), 1);
            c.send(r, T_UNLINKAT, Enc::new().u32(afid).str("secret").u32(0), 2);
            assert_eq!(held_tags(r), [1], "the remove waits for the walk");
            run_tag(r, 1);
            assert_eq!(Dec::new(&the_reply(r, &mut c, 1)).u16(), 2, "walked");
            assert_eq!(held_tags(r), [2], "then removed");
            run_tag(r, 2);
            the_reply(r, &mut c, 2);
            r.mode = RunMode::Inline;
            c.unlinkat(r, 0, "a", AT_REMOVEDIR).unwrap();
            c.symlink(r, 0, "a", out.to_str().unwrap()).unwrap();
            assert_eq!(
                c.lopen(r, 100, O_RDONLY).err(),
                Some(116),
                "the walked fid is stale once its directory is gone"
            );
            // A mkdir is on its way to the backend when the guest removes its directory.
            r.mode = RunMode::Held;
            let mkdir = Enc::new().u32(bfid).str("planted").u32(0o755).u32(0);
            c.send(r, T_MKDIR, mkdir, 3);
            c.send(r, T_UNLINKAT, Enc::new().u32(0).str("b").u32(0x200), 4);
            assert_eq!(held_tags(r), [3]);
            run_tag(r, 3);
            the_reply(r, &mut c, 3);
            run_tag(r, 4);
            assert_eq!(
                errnos(c.replies(r)),
                [(4, Some(39))],
                "the rmdir ran after the mkdir, and found its directory"
            );
            assert!(host::metadata(dir.join("b/planted")).unwrap().is_dir());
            // A rename is in the backend: path requests wait for it, then see where things went.
            let rename = Enc::new().u32(0).str("b").u32(0).str("c");
            c.send(r, T_RENAMEAT, rename, 5);
            c.send(r, T_WALK, walk_body(bfid, 101, &["planted"]), 6);
            assert_eq!(held_tags(r), [5]);
            run_tag(r, 5);
            the_reply(r, &mut c, 5);
            assert_eq!(held_tags(r), [6]);
            run_tag(r, 6);
            assert_eq!(Dec::new(&the_reply(r, &mut c, 6)).u16(), 1);
            r.mode = RunMode::Inline;
            assert_eq!(
                c.getattr(r, 101).unwrap().mode & 0o170_000,
                0o040_000,
                "the walk ran after the rename, below the directory's new name"
            );
            assert_eq!(list(out), ["secret"], "nothing was created outside");
        });
    }

    #[test]
    fn a_host_folder_known_by_several_names() {
        each_way_walk(|dir, out, walk| {
            host::write(out.join("secret"), "host-only\n").unwrap();
            for d in ["a", "b"] {
                host::create_dir(dir.join(d)).unwrap();
                host::write(dir.join(d).join("secret"), "guest\n").unwrap();
            }
            let mut rig = P9Rig::new(RunMode::Inline);
            let r = &mut rig;
            let target = out.to_str().unwrap();
            let (_, mut c) = r.mount(Arc::new(Lower(host_fs(dir, walk))), opts());
            // Removed under another spelling.
            let kept = to(r, &mut c, 0, &["a", "secret"]);
            let kept_dir = to(r, &mut c, 0, &["a"]);
            let upper = to(r, &mut c, 0, &["A"]);
            c.unlinkat(r, upper, "secret", 0).unwrap();
            c.unlinkat(r, 0, "A", AT_REMOVEDIR).unwrap();
            c.symlink(r, 0, "a", target).unwrap();
            assert_eq!(c.lopen(r, kept, O_RDONLY).err(), Some(116));
            assert_eq!(c.getattr(r, kept).err(), Some(116));
            assert_eq!(c.walk(r, kept_dir, &["secret"]).err(), Some(116));
            assert_eq!(c.mkdir(r, kept_dir, "planted").err(), Some(116));
            // Renamed under another spelling: that fid cannot follow and is stale; one under the
            // spelling used follows.
            let other = to(r, &mut c, 0, &["b", "secret"]);
            let used = to(r, &mut c, 0, &["B", "secret"]);
            c.renameat(r, 0, "B", 0, "moved").unwrap();
            c.symlink(r, 0, "b", target).unwrap();
            assert_eq!(c.lopen(r, other, O_RDONLY).err(), Some(116));
            c.lopen(r, used, O_RDONLY).unwrap();
            assert_eq!(c.read(r, used, 0, 100).unwrap(), b"guest\n");
            // A rename to another spelling of the same name replaces nothing.
            let in_moved = to(r, &mut c, 0, &["moved", "secret"]);
            c.renameat(r, 0, "moved", 0, "MOVED").unwrap();
            assert_eq!(c.getattr(r, in_moved).unwrap().size, 6);
            // A fid moved by a rename is found under its new directories, one of them renamed
            // under another spelling.
            host::create_dir(out.join("x")).unwrap();
            host::write(out.join("x/secret"), "host-only\n").unwrap();
            for (up, name) in [(&[][..], "p"), (&["p"][..], "x"), (&[][..], "q")] {
                let d = to(r, &mut c, 0, up);
                c.mkdir(r, d, name).unwrap();
            }
            host::write(dir.join("p/x/secret"), "guest\n").unwrap();
            let deep = to(r, &mut c, 0, &["p", "x", "secret"]);
            let deep_dir = to(r, &mut c, 0, &["p", "x"]);
            let (p, q) = (to(r, &mut c, 0, &["p"]), to(r, &mut c, 0, &["q"]));
            c.renameat(r, p, "x", q, "x").unwrap();
            assert_eq!(c.getattr(r, deep).unwrap().size, 6);
            c.renameat(r, 0, "Q", 0, "r").unwrap();
            c.symlink(r, 0, "q", target).unwrap();
            assert_eq!(c.lopen(r, deep, O_RDWR).err(), Some(116));
            assert_eq!(c.mkdir(r, deep_dir, "planted").err(), Some(116));
            // A file fid whose name the guest makes a directory under another spelling never
            // becomes a directory fid.
            host::write(dir.join("f"), "file\n").unwrap();
            let ffid = to(r, &mut c, 0, &["f"]);
            c.unlinkat(r, 0, "F", 0).unwrap();
            c.mkdir(r, 0, "F").unwrap();
            assert_eq!(c.lopen(r, ffid, O_RDONLY).err(), Some(116));
            c.unlinkat(r, 0, "F", AT_REMOVEDIR).unwrap();
            c.symlink(r, 0, "f", target).unwrap();
            assert_eq!(c.readdir(r, ffid, 0, 8192).err(), Some(20));
            assert_eq!(c.walk(r, ffid, &["secret"]).err(), Some(20));
            assert_eq!(list(out), ["secret", "x"]);
            assert_eq!(list(&out.join("x")), ["secret"]);
            assert_eq!(host::read(out.join("x/secret")).unwrap(), b"host-only\n");
            assert_eq!(list(dir), ["a", "b", "f", "moved", "p", "q", "r"]);
            assert_eq!(list(&dir.join("moved")), ["secret"], "nothing planted");
            assert_eq!(list(&dir.join("p")), [""; 0]);
            assert_eq!(list(&dir.join("r/x")), ["secret"]);
        });
    }

    #[test]
    fn fids_moved_out_stay_good_on_a_host_folder() {
        each_way_walk(|dir, _, walk| {
            for d in ["a", "a/sub", "b", "c", "c/sub"] {
                host::create_dir(dir.join(d)).unwrap();
            }
            host::write(dir.join("a/f"), "data\n").unwrap();
            host::write(dir.join("c/f"), "data\n").unwrap();
            let mut rig = P9Rig::new(RunMode::Inline);
            let r = &mut rig;
            let (_, mut c) = r.mount(host_fs(dir, walk), opts());
            let a = to(r, &mut c, 0, &["a"]);
            let b = to(r, &mut c, 0, &["b"]);
            let cd = to(r, &mut c, 0, &["c"]);
            for (from, how) in [(a, "removed"), (cd, "renamed")] {
                let f = to(r, &mut c, from, &["f"]);
                let sub = to(r, &mut c, from, &["sub"]);
                c.renameat(r, from, "f", b, &format!("f-{how}")).unwrap();
                c.renameat(r, from, "sub", b, &format!("sub-{how}"))
                    .unwrap();
                if how == "removed" {
                    c.unlinkat(r, 0, "a", AT_REMOVEDIR).unwrap();
                } else {
                    c.renameat(r, 0, "c", 0, "elsewhere").unwrap();
                }
                assert_eq!(c.getattr(r, f).unwrap().size, 5, "{how}");
                c.lopen(r, f, O_RDONLY).unwrap();
                assert_eq!(c.read(r, f, 0, 10).unwrap(), b"data\n");
                c.mkdir(r, sub, "x").unwrap();
                let made = host::metadata(dir.join(format!("b/sub-{how}/x"))).unwrap();
                assert!(made.is_dir(), "{how}");
            }
        });
    }
}
