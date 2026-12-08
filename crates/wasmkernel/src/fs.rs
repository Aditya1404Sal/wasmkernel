// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The interface of a host file system mounted in the guest: what a file
//! system implements (`Fs`, `FsFile`) and the shapes it takes and returns.

use std::{fmt, io, time::SystemTime};

macro_rules! errnos {
    ($($v:ident $name:literal $linux:literal $host:ident),* $(,)?) => {
        /// A Linux errno, by name; values are Linux's whatever the host is.
        #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
        pub enum Errno { $($v),* }

        impl Errno {
            /// The Linux value (Node's ERRNO table, js/core/fs.ts).
            pub fn linux(self) -> u32 {
                match self { $(Errno::$v => $linux),* }
            }

            /// The name, such as "ENOENT".
            pub fn name(self) -> &'static str {
                match self { $(Errno::$v => $name),* }
            }

            /// The errno with Linux value `n`, if the table has it.
            pub fn from_linux(n: u32) -> Option<Errno> {
                match n {
                    $($linux => Some(Errno::$v),)*
                    _ => None,
                }
            }

            /// The errno of a name, including the aliases EWOULDBLOCK and ENOTSUP.
            pub fn from_name(name: &str) -> Option<Errno> {
                match name {
                    "EWOULDBLOCK" => Some(Errno::Eagain),
                    "ENOTSUP" => Some(Errno::Eopnotsupp),
                    $($name => Some(Errno::$v),)*
                    _ => None,
                }
            }

            /// The errno for the host's libc constant, matched by name.
            pub fn from_host(raw: i32) -> Option<Errno> {
                match raw {
                    $(libc::$host => Some(Errno::$v),)*
                    #[cfg(target_os = "macos")]
                    libc::ENOTSUP => Some(Errno::Eopnotsupp),
                    _ => None,
                }
            }
        }
    };
}

errnos! {
    Eperm "EPERM" 1 EPERM, Enoent "ENOENT" 2 ENOENT, Eintr "EINTR" 4 EINTR, Eio "EIO" 5 EIO,
    Enxio "ENXIO" 6 ENXIO, E2big "E2BIG" 7 E2BIG, Enoexec "ENOEXEC" 8 ENOEXEC, Ebadf "EBADF" 9 EBADF,
    Eagain "EAGAIN" 11 EAGAIN, Enomem "ENOMEM" 12 ENOMEM, Eacces "EACCES" 13 EACCES,
    Efault "EFAULT" 14 EFAULT, Ebusy "EBUSY" 16 EBUSY, Eexist "EEXIST" 17 EEXIST, Exdev "EXDEV" 18 EXDEV,
    Enodev "ENODEV" 19 ENODEV, Enotdir "ENOTDIR" 20 ENOTDIR, Eisdir "EISDIR" 21 EISDIR,
    Einval "EINVAL" 22 EINVAL, Enfile "ENFILE" 23 ENFILE, Emfile "EMFILE" 24 EMFILE,
    Enotty "ENOTTY" 25 ENOTTY, Etxtbsy "ETXTBSY" 26 ETXTBSY, Efbig "EFBIG" 27 EFBIG,
    Enospc "ENOSPC" 28 ENOSPC, Espipe "ESPIPE" 29 ESPIPE, Erofs "EROFS" 30 EROFS,
    Emlink "EMLINK" 31 EMLINK, Epipe "EPIPE" 32 EPIPE, Erange "ERANGE" 34 ERANGE,
    Edeadlk "EDEADLK" 35 EDEADLK, Enametoolong "ENAMETOOLONG" 36 ENAMETOOLONG,
    Enolck "ENOLCK" 37 ENOLCK, Enosys "ENOSYS" 38 ENOSYS, Enotempty "ENOTEMPTY" 39 ENOTEMPTY,
    Eloop "ELOOP" 40 ELOOP, Enodata "ENODATA" 61 ENODATA, Eproto "EPROTO" 71 EPROTO,
    Eoverflow "EOVERFLOW" 75 EOVERFLOW, Eilseq "EILSEQ" 84 EILSEQ, Eopnotsupp "EOPNOTSUPP" 95 EOPNOTSUPP,
    Econnaborted "ECONNABORTED" 103 ECONNABORTED, Econnreset "ECONNRESET" 104 ECONNRESET,
    Enotconn "ENOTCONN" 107 ENOTCONN, Etimedout "ETIMEDOUT" 110 ETIMEDOUT, Estale "ESTALE" 116 ESTALE,
    Edquot "EDQUOT" 122 EDQUOT, Ecanceled "ECANCELED" 125 ECANCELED,
}

/// An error a file system answers with: an errno and a message.
#[derive(Clone, Debug, PartialEq)]
pub struct FsError {
    pub errno: Errno,
    pub message: String,
    report: bool,
}

impl FsError {
    pub fn new(errno: Errno, message: impl Into<String>) -> FsError {
        FsError {
            errno,
            message: message.into(),
            report: false,
        }
    }

    /// The errno with its name as the message.
    pub fn of(errno: Errno) -> FsError {
        FsError::new(errno, errno.name())
    }

    /// EIO that the server also logs (a panic, an unknown host errno).
    pub fn unexpected(message: impl Into<String>) -> FsError {
        FsError {
            errno: Errno::Eio,
            message: message.into(),
            report: true,
        }
    }

    /// A known host errno by name; anything else is unexpected.
    pub fn from_io(e: &io::Error) -> FsError {
        match e.raw_os_error().and_then(Errno::from_host) {
            Some(errno) => FsError::new(errno, e.to_string()),
            None => FsError::unexpected(e.to_string()),
        }
    }

    /// Whether the server logs this error.
    pub fn reported(&self) -> bool {
        self.report
    }
}

impl fmt::Display for FsError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let code = self.errno.name();
        if self.message.is_empty() || self.message == code {
            f.write_str(code)
        } else {
            write!(f, "{code}: {}", self.message)
        }
    }
}

impl std::error::Error for FsError {}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum FileKind {
    #[default]
    File,
    Dir,
    Symlink,
}

/// A file's attributes; a missing field takes the server's default.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct FsAttr {
    pub kind: FileKind,
    pub mode: Option<u32>,
    pub size: Option<u64>,
    pub uid: Option<u32>,
    pub gid: Option<u32>,
    pub nlink: Option<u64>,
    pub atime: Option<SystemTime>,
    pub mtime: Option<SystemTime>,
    pub ctime: Option<SystemTime>,
    pub ino: Option<u64>,
    pub dev: Option<u64>,
    pub version: Option<u32>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct FsDirEntry {
    pub name: String,
    pub kind: FileKind,
    pub ino: Option<u64>,
    pub dev: Option<u64>,
}

#[derive(Clone, Debug, Default, PartialEq)]
pub struct FsSetAttr {
    pub mode: Option<u32>,
    pub uid: Option<u32>,
    pub gid: Option<u32>,
    pub size: Option<u64>,
    pub atime: Option<SystemTime>,
    pub mtime: Option<SystemTime>,
}

#[derive(Clone, Debug, Default, PartialEq)]
pub struct FsStatFs {
    pub bsize: Option<u32>,
    pub blocks: Option<u64>,
    pub bfree: Option<u64>,
    pub bavail: Option<u64>,
    pub files: Option<u64>,
    pub ffree: Option<u64>,
    pub namelen: Option<u32>,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct FsOpenFlags {
    pub read: bool,
    pub write: bool,
    pub truncate: bool,
    pub append: bool,
}

/// Which optional methods of an `FsFile` it has.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct FileCaps {
    pub write: bool,
    pub getattr: bool,
    pub setattr: bool,
}

/// An open file; dropping it closes it.
pub trait FsFile: Send + Sync {
    /// Which of `write`, `getattr` and `setattr` this file implements.
    fn caps(&self) -> FileCaps {
        FileCaps::default()
    }
    fn read(&self, offset: u64, len: u32) -> Result<Vec<u8>, FsError>;
    fn write(&self, _offset: u64, _data: &[u8]) -> Result<u32, FsError> {
        Err(FsError::of(Errno::Eacces))
    }
    fn getattr(&self) -> Result<FsAttr, FsError> {
        Err(FsError::of(Errno::Eopnotsupp))
    }
    fn setattr(&self, _attr: &FsSetAttr) -> Result<(), FsError> {
        Err(FsError::of(Errno::Eopnotsupp))
    }
    fn fsync(&self) -> Result<(), FsError> {
        Ok(())
    }
}

/// A blocking file system; a method left out answers as Node's does.
pub trait Fs: Send + Sync {
    fn getattr(&self, path: &str) -> Result<FsAttr, FsError>;
    fn readdir(&self, path: &str) -> Result<Vec<FsDirEntry>, FsError>;
    fn open(&self, path: &str, flags: FsOpenFlags) -> Result<Box<dyn FsFile>, FsError>;
    fn create(&self, _path: &str, _mode: u32) -> Result<Box<dyn FsFile>, FsError> {
        Err(FsError::of(Errno::Erofs))
    }
    fn mkdir(&self, _path: &str, _mode: u32) -> Result<(), FsError> {
        Err(FsError::of(Errno::Erofs))
    }
    fn symlink(&self, _path: &str, _target: &str) -> Result<(), FsError> {
        Err(FsError::of(Errno::Eopnotsupp))
    }
    fn readlink(&self, _path: &str) -> Result<String, FsError> {
        Err(FsError::of(Errno::Einval))
    }
    fn remove(&self, _path: &str, _dir: bool) -> Result<(), FsError> {
        Err(FsError::of(Errno::Erofs))
    }
    fn rename(&self, _from: &str, _to: &str) -> Result<(), FsError> {
        Err(FsError::of(Errno::Erofs))
    }
    fn link(&self, _target: &str, _path: &str) -> Result<(), FsError> {
        Err(FsError::of(Errno::Eperm))
    }
    fn setattr(&self, _path: &str, _attr: &FsSetAttr) -> Result<(), FsError> {
        Err(FsError::of(Errno::Erofs))
    }
    fn statfs(&self) -> Result<FsStatFs, FsError> {
        Ok(FsStatFs::default())
    }
    /// Called once, when the last mount of this file system is gone.
    fn close(&self) {}
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn from_linux_inverts_linux() {
        assert_eq!(Errno::from_linux(2), Some(Errno::Enoent));
        assert_eq!(Errno::from_linux(125), Some(Errno::Ecanceled));
        assert_eq!(Errno::from_linux(0), None);
        assert_eq!(Errno::from_linux(4_000), None);
        for n in 0..200 {
            if let Some(e) = Errno::from_linux(n) {
                assert_eq!(e.linux(), n);
            }
        }
    }

    #[test]
    fn the_errno_table_is_nodes() {
        let table: &[(Errno, &str, u32)] = &[
            (Errno::Eperm, "EPERM", 1),
            (Errno::Enoent, "ENOENT", 2),
            (Errno::Eintr, "EINTR", 4),
            (Errno::Eio, "EIO", 5),
            (Errno::Enxio, "ENXIO", 6),
            (Errno::E2big, "E2BIG", 7),
            (Errno::Enoexec, "ENOEXEC", 8),
            (Errno::Ebadf, "EBADF", 9),
            (Errno::Eagain, "EAGAIN", 11),
            (Errno::Enomem, "ENOMEM", 12),
            (Errno::Eacces, "EACCES", 13),
            (Errno::Efault, "EFAULT", 14),
            (Errno::Ebusy, "EBUSY", 16),
            (Errno::Eexist, "EEXIST", 17),
            (Errno::Exdev, "EXDEV", 18),
            (Errno::Enodev, "ENODEV", 19),
            (Errno::Enotdir, "ENOTDIR", 20),
            (Errno::Eisdir, "EISDIR", 21),
            (Errno::Einval, "EINVAL", 22),
            (Errno::Enfile, "ENFILE", 23),
            (Errno::Emfile, "EMFILE", 24),
            (Errno::Enotty, "ENOTTY", 25),
            (Errno::Etxtbsy, "ETXTBSY", 26),
            (Errno::Efbig, "EFBIG", 27),
            (Errno::Enospc, "ENOSPC", 28),
            (Errno::Espipe, "ESPIPE", 29),
            (Errno::Erofs, "EROFS", 30),
            (Errno::Emlink, "EMLINK", 31),
            (Errno::Epipe, "EPIPE", 32),
            (Errno::Erange, "ERANGE", 34),
            (Errno::Edeadlk, "EDEADLK", 35),
            (Errno::Enametoolong, "ENAMETOOLONG", 36),
            (Errno::Enolck, "ENOLCK", 37),
            (Errno::Enosys, "ENOSYS", 38),
            (Errno::Enotempty, "ENOTEMPTY", 39),
            (Errno::Eloop, "ELOOP", 40),
            (Errno::Enodata, "ENODATA", 61),
            (Errno::Eproto, "EPROTO", 71),
            (Errno::Eoverflow, "EOVERFLOW", 75),
            (Errno::Eilseq, "EILSEQ", 84),
            (Errno::Eopnotsupp, "EOPNOTSUPP", 95),
            (Errno::Econnaborted, "ECONNABORTED", 103),
            (Errno::Econnreset, "ECONNRESET", 104),
            (Errno::Enotconn, "ENOTCONN", 107),
            (Errno::Etimedout, "ETIMEDOUT", 110),
            (Errno::Estale, "ESTALE", 116),
            (Errno::Edquot, "EDQUOT", 122),
            (Errno::Ecanceled, "ECANCELED", 125),
        ];
        assert_eq!(table.len(), 48);
        for &(e, name, value) in table {
            assert_eq!(e.name(), name);
            assert_eq!(e.linux(), value, "{name}");
            assert_eq!(Errno::from_name(name), Some(e));
        }
        assert_eq!(Errno::from_name("EWOULDBLOCK"), Some(Errno::Eagain));
        assert_eq!(Errno::from_name("ENOTSUP"), Some(Errno::Eopnotsupp));
        assert_eq!(Errno::from_name("EFOO"), None);
    }

    #[test]
    fn host_errnos_map_by_name() {
        assert_eq!(
            Errno::from_host(libc::ENOTEMPTY).map(Errno::linux),
            Some(39)
        );
        assert_eq!(Errno::from_host(libc::ELOOP).map(Errno::linux), Some(40));
        assert_eq!(
            Errno::from_host(libc::ENAMETOOLONG).map(Errno::linux),
            Some(36)
        );
        assert_eq!(
            Errno::from_host(libc::EOPNOTSUPP).map(Errno::linux),
            Some(95)
        );
        assert_eq!(Errno::from_host(libc::ESTALE).map(Errno::linux), Some(116));
        assert_eq!(Errno::from_host(libc::EDQUOT).map(Errno::linux), Some(122));
        assert_eq!(Errno::from_host(libc::EAGAIN).map(Errno::linux), Some(11));
        assert_eq!(Errno::from_host(libc::EDEADLK).map(Errno::linux), Some(35));
        #[cfg(target_os = "macos")]
        assert_eq!(Errno::from_host(libc::ENOTSUP), Some(Errno::Eopnotsupp));
        assert_eq!(Errno::from_host(4095), None);
    }

    #[test]
    fn fs_errors_print_and_report_as_node() {
        assert_eq!(FsError::of(Errno::Enoent).to_string(), "ENOENT");
        assert_eq!(
            FsError::new(Errno::Eacces, "denied").to_string(),
            "EACCES: denied"
        );
        assert_eq!(FsError::new(Errno::Eacces, "EACCES").to_string(), "EACCES");
        let e = FsError::from_io(&io::Error::from_raw_os_error(libc::EACCES));
        assert_eq!(e.errno, Errno::Eacces);
        assert!(!e.reported());
        let e = FsError::from_io(&io::Error::from_raw_os_error(4095));
        assert!(e.errno == Errno::Eio && e.reported());
        let e = FsError::unexpected("x");
        assert!(e.errno == Errno::Eio && e.reported());
        let e = FsError::from_io(&io::Error::other("y"));
        assert!(e.errno == Errno::Eio && e.reported());
    }

    struct Bare;
    impl Fs for Bare {
        fn getattr(&self, _: &str) -> Result<FsAttr, FsError> {
            Ok(FsAttr::default())
        }
        fn readdir(&self, _: &str) -> Result<Vec<FsDirEntry>, FsError> {
            Ok(Vec::new())
        }
        fn open(&self, _: &str, _: FsOpenFlags) -> Result<Box<dyn FsFile>, FsError> {
            Ok(Box::new(BareFile))
        }
    }
    struct BareFile;
    impl FsFile for BareFile {
        fn read(&self, _: u64, _: u32) -> Result<Vec<u8>, FsError> {
            Ok(Vec::new())
        }
    }

    #[test]
    fn missing_methods_answer_as_node() {
        let fs = Bare;
        let code = |r: Result<(), FsError>| r.unwrap_err().errno;
        assert_eq!(fs.create("a", 0).err().unwrap().errno, Errno::Erofs);
        assert_eq!(code(fs.mkdir("a", 0)), Errno::Erofs);
        assert_eq!(code(fs.symlink("a", "b")), Errno::Eopnotsupp);
        assert_eq!(fs.readlink("a").unwrap_err().errno, Errno::Einval);
        assert_eq!(code(fs.remove("a", false)), Errno::Erofs);
        assert_eq!(code(fs.rename("a", "b")), Errno::Erofs);
        assert_eq!(code(fs.link("a", "b")), Errno::Eperm);
        assert_eq!(code(fs.setattr("a", &FsSetAttr::default())), Errno::Erofs);
        assert_eq!(fs.statfs(), Ok(FsStatFs::default()));
        fs.close();
        let f = BareFile;
        assert_eq!(f.caps(), FileCaps::default());
        assert_eq!(f.fsync(), Ok(()));
        assert_eq!(f.write(0, b"x").unwrap_err().errno, Errno::Eacces);
    }
}
