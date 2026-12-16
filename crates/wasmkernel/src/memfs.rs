// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! `MemFs`: an in-memory file system to mount in the guest, a port of Node's
//! `MemoryFs` (js/core/memfs.ts): the host fills and reads it, the guest
//! changes it through `Fs`, and those changes go to listeners.

use std::{
    collections::{BTreeMap, HashMap, VecDeque},
    mem,
    panic::{AssertUnwindSafe, catch_unwind},
    sync::{Arc, Mutex, PoisonError},
    time::SystemTime,
};

use crate::fs::{
    Errno, FileCaps, FileKind, Fs, FsAttr, FsDirEntry, FsError, FsFile, FsOpenFlags, FsSetAttr,
    FsStatFs,
};

const ROOT: u64 = 1;
/// Node's FS_DEFAULT_OWNER: the uid and gid of a file until it is changed.
const OWNER: u32 = 1000;

type Computed = Arc<dyn Fn() -> Vec<u8> + Send + Sync>;
type Listener = Arc<dyn Fn(&MemChange) + Send + Sync>;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ChangeKind {
    Create,
    Write,
    Truncate,
    Setattr,
    Mkdir,
    Symlink,
    Remove,
    Rename,
}

/// A change the guest made through `Fs`, as `MemFs::on_change` reports it.
#[derive(Clone, Debug, PartialEq)]
pub struct MemChange {
    pub kind: ChangeKind,
    pub path: String,
    /// Rename: the new path; symlink: the target.
    pub to: Option<String>,
}

impl MemChange {
    fn new(kind: ChangeKind, path: &str) -> MemChange {
        MemChange {
            kind,
            path: path.to_string(),
            to: None,
        }
    }
}

/// `MemFs::rm`: a non-empty directory only with `recursive`, a missing path only with `force`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RmOptions {
    pub recursive: bool,
    pub force: bool,
}

/// What `MemFs::on_change` returns, for `off_change`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ListenerId(u64);

/// An in-memory `Fs` that the host fills and reads, and the guest reads and writes. Give a
/// guest you do not trust a capacity (`with_capacity`): without one its files can grow host memory.
#[derive(Clone, Default)]
pub struct MemFs(Arc<Shared>);

impl MemFs {
    /// With no capacity, as Node's `MemoryFs`.
    pub fn new() -> MemFs {
        MemFs::default()
    }

    /// At most `bytes` in all (file data, names, link targets and 64 per inode; the host's
    /// writes count too); past it ENOSPC.
    pub fn with_capacity(bytes: u64) -> MemFs {
        let fs = MemFs::default();
        fs.0.with(|s| s.tree.cap = Some(bytes));
        fs
    }

    /// Creates or replaces a file, and its parents; an existing file keeps its inode.
    pub fn write_file(&self, path: &str, data: impl Into<Vec<u8>>) -> Result<(), FsError> {
        let data = data.into();
        self.0
            .with(|s| s.tree.write_file(path, Content::Data(data)))
    }

    /// As `write_file`, with `f` evaluated once per open (and by `read_file`).
    pub fn write_computed(
        &self,
        path: &str,
        f: impl Fn() -> Vec<u8> + Send + Sync + 'static,
    ) -> Result<(), FsError> {
        let f: Computed = Arc::new(f);
        // A failed write drops its copy under the lock; this one goes after.
        let keep = f.clone();
        let r = self
            .0
            .with(|s| s.tree.write_file(path, Content::Computed(f)));
        drop(keep);
        r
    }

    /// Creates a symbolic link at `path` to `target`, and its parents.
    pub fn write_link(&self, path: &str, target: &str) -> Result<(), FsError> {
        self.0.with(|s| s.tree.write_link(path, target))
    }

    /// Creates a directory and its parents; one that exists is no error.
    pub fn mkdirp(&self, path: &str) -> Result<(), FsError> {
        self.0.with(|s| s.tree.mkdirp(path))
    }

    /// A file's bytes (a computed file is evaluated).
    pub fn read_file(&self, path: &str) -> Result<Vec<u8>, FsError> {
        let bytes = self.0.with(|s| {
            let n = s.tree.node(s.tree.lookup(path)?)?;
            match &n.body {
                Body::File { data, computed, .. } => Ok(match computed {
                    Some(f) => Bytes::Later(f.clone()),
                    None => Bytes::Now(data.clone()),
                }),
                Body::Dir(_) => Err(FsError::new(Errno::Eisdir, path)),
                Body::Link(_) => Err(FsError::new(Errno::Einval, path)),
            }
        })?;
        Ok(bytes.get())
    }

    pub fn rm(&self, path: &str, opts: RmOptions) -> Result<(), FsError> {
        self.0.with(|s| s.tree.rm(path, opts))
    }

    /// Moves a file or directory, replacing a file (or an empty directory) at `to`.
    pub fn mv(&self, from: &str, to: &str) -> Result<(), FsError> {
        self.0.with(|s| s.tree.rename(from, to))
    }

    /// The names in a directory in insertion order; none for a missing directory.
    pub fn list(&self, dir: &str) -> Vec<String> {
        self.0.with(|s| {
            let n = s.tree.lookup(dir).and_then(|ino| s.tree.node(ino));
            match n.map(|n| n.children()) {
                Ok(Some(ch)) => ch.iter().map(|(name, _)| name.to_string()).collect(),
                _ => Vec::new(),
            }
        })
    }

    /// A path's attributes, or None if it is not there.
    pub fn stat(&self, path: &str) -> Option<FsAttr> {
        self.0.attr_of(path).ok()
    }

    pub fn exists(&self, path: &str) -> bool {
        self.0.with(|s| s.tree.lookup(path).is_ok())
    }

    /// Calls `f` for each change the guest makes, after the change, outside the lock.
    pub fn on_change(&self, f: impl Fn(&MemChange) + Send + Sync + 'static) -> ListenerId {
        let f: Listener = Arc::new(f);
        self.0.with(|s| {
            let id = ListenerId(s.next_listener);
            s.next_listener += 1;
            s.listeners.push((id, f));
            id
        })
    }

    pub fn off_change(&self, id: ListenerId) {
        let gone = self.0.with(|s| {
            let at = s.listeners.iter().position(|(i, _)| *i == id)?;
            Some(s.listeners.remove(at))
        });
        drop(gone);
    }
}

impl Fs for MemFs {
    fn getattr(&self, path: &str) -> Result<FsAttr, FsError> {
        self.0.attr_of(path)
    }

    fn readdir(&self, path: &str) -> Result<Vec<FsDirEntry>, FsError> {
        self.0.with(|s| {
            let n = s.tree.node(s.tree.lookup(path)?)?;
            let ch = n
                .children()
                .ok_or_else(|| FsError::new(Errno::Enotdir, path))?;
            ch.iter()
                .map(|(name, ino)| {
                    Ok(FsDirEntry {
                        name: name.to_string(),
                        kind: s.tree.node(ino)?.kind(),
                        ino: Some(ino),
                        dev: None,
                    })
                })
                .collect()
        })
    }

    fn readlink(&self, path: &str) -> Result<String, FsError> {
        self.0
            .with(|s| match &s.tree.node(s.tree.lookup(path)?)?.body {
                Body::Link(target) => Ok(target.clone()),
                _ => Err(FsError::new(Errno::Einval, path)),
            })
    }

    fn open(&self, path: &str, flags: FsOpenFlags) -> Result<Box<dyn FsFile>, FsError> {
        self.0.open(path, |t| t.open(path, flags))
    }

    fn create(&self, path: &str, mode: u32) -> Result<Box<dyn FsFile>, FsError> {
        self.0.open(path, |t| t.create(path, mode))
    }

    fn mkdir(&self, path: &str, mode: u32) -> Result<(), FsError> {
        self.0.edit(|t| {
            let (dir, name) = t.new_entry(path)?;
            t.fits(NODE + name.len() as u64)?;
            let ino = t.add(Node::new(Body::Dir(Children::default()), mode & 0o7777));
            t.link(dir, name, ino)?;
            let d = t.node_mut(dir)?;
            d.nlink += 1;
            d.changed();
            Ok(((), MemChange::new(ChangeKind::Mkdir, path)))
        })
    }

    fn symlink(&self, path: &str, target: &str) -> Result<(), FsError> {
        self.0.edit(|t| {
            let (dir, name) = t.new_entry(path)?;
            t.fits(NODE + (name.len() + target.len()) as u64)?;
            let ino = t.add(Node::new(Body::Link(target.to_string()), 0o777));
            t.link(dir, name, ino)?;
            t.node_mut(dir)?.changed();
            let mut c = MemChange::new(ChangeKind::Symlink, path);
            c.to = Some(target.to_string());
            Ok(((), c))
        })
    }

    fn remove(&self, path: &str, dir: bool) -> Result<(), FsError> {
        self.0.edit(|t| {
            let (parent, name) = t.dir_of(path)?;
            let ino = t
                .child(parent, name)?
                .ok_or_else(|| FsError::new(Errno::Enoent, path))?;
            let n = t.node(ino)?;
            let is_dir = n.children().is_some();
            if dir && !is_dir {
                return Err(FsError::new(Errno::Enotdir, path));
            }
            if !dir && is_dir {
                return Err(FsError::new(Errno::Eisdir, path));
            }
            if n.children().is_some_and(|c| !c.is_empty()) {
                return Err(FsError::new(Errno::Enotempty, path));
            }
            t.unlink(parent, name, ino)?;
            Ok(((), MemChange::new(ChangeKind::Remove, path)))
        })
    }

    fn rename(&self, from: &str, to: &str) -> Result<(), FsError> {
        self.0.edit(|t| {
            t.rename(from, to)?;
            let mut c = MemChange::new(ChangeKind::Rename, from);
            c.to = Some(to.to_string());
            Ok(((), c))
        })
    }

    fn setattr(&self, path: &str, attr: &FsSetAttr) -> Result<(), FsError> {
        self.0.edit(|t| {
            t.setattr(t.lookup(path)?, attr)?;
            let kind = match attr.size {
                Some(_) => ChangeKind::Truncate,
                None => ChangeKind::Setattr,
            };
            Ok(((), MemChange::new(kind, path)))
        })
    }

    fn statfs(&self) -> Result<FsStatFs, FsError> {
        Ok(self.0.with(|s| s.tree.statfs()))
    }
}

/// The tree, the listeners and the changes not yet told, under one lock.
#[derive(Default)]
struct Shared(Mutex<State>);

#[derive(Default)]
struct State {
    tree: Tree,
    listeners: Vec<(ListenerId, Listener)>,
    next_listener: u64,
    pending: VecDeque<MemChange>,
    /// A thread is telling `pending` to the listeners.
    delivering: bool,
}

impl State {
    /// Queues a change; true when the caller is to deliver it.
    fn report(&mut self, c: MemChange) -> bool {
        if self.listeners.is_empty() {
            return false;
        }
        self.pending.push_back(c);
        !mem::replace(&mut self.delivering, true)
    }

    /// The oldest queued change and the listeners to tell; none ends the delivery.
    fn next_change(&mut self) -> Option<(MemChange, Vec<Listener>)> {
        let Some(c) = self.pending.pop_front() else {
            self.delivering = false;
            return None;
        };
        Some((c, self.listeners.iter().map(|(_, l)| l.clone()).collect()))
    }
}

impl Shared {
    /// Runs `f` under the lock; computed files it let go are dropped after.
    fn with<T>(&self, f: impl FnOnce(&mut State) -> T) -> T {
        let mut s = self.0.lock().unwrap_or_else(PoisonError::into_inner);
        let v = f(&mut s);
        let trash = mem::take(&mut s.tree.trash);
        drop(s);
        drop(trash);
        v
    }

    /// A change through `Fs`: `f` under the lock, then its report.
    fn edit<T>(
        &self,
        f: impl FnOnce(&mut Tree) -> Result<(T, MemChange), FsError>,
    ) -> Result<T, FsError> {
        let (v, deliver) = self.with(|s| {
            let (v, c) = f(&mut s.tree)?;
            Ok::<_, FsError>((v, s.report(c)))
        })?;
        if deliver {
            self.deliver();
        }
        Ok(v)
    }

    /// Tells the queued changes in order; one thread at a time, so a listener may change the tree.
    fn deliver(&self) {
        while let Some((c, listeners)) = self.with(State::next_change) {
            for l in listeners {
                // Node ignores a listener's throw; a panic here must not stop the others.
                let _ = catch_unwind(AssertUnwindSafe(|| l(&c)));
            }
        }
    }

    /// An open file from `f` (it counts the open); a computed one is evaluated after its report.
    fn open(
        self: &Arc<Shared>,
        path: &str,
        f: impl FnOnce(&mut Tree) -> Result<Opened, FsError>,
    ) -> Result<Box<dyn FsFile>, FsError> {
        let (ino, computed, deliver) = self.with(|s| {
            let (ino, computed, change) = f(&mut s.tree)?;
            let deliver = change.is_some_and(|c| s.report(c));
            Ok::<_, FsError>((ino, computed, deliver))
        })?;
        let mut file = MemFile {
            fs: self.clone(),
            ino,
            path: path.to_string(),
            snapshot: None,
        };
        if deliver {
            self.deliver();
        }
        if let Some(f) = computed {
            file.snapshot = Some(f());
        }
        Ok(Box::new(file))
    }

    /// A path's attributes; a computed file is evaluated for its size.
    fn attr_of(&self, path: &str) -> Result<FsAttr, FsError> {
        let (mut a, computed) = self.with(|s| {
            let ino = s.tree.lookup(path)?;
            let n = s.tree.node(ino)?;
            Ok::<_, FsError>((n.attr(ino), n.computed()))
        })?;
        if let Some(f) = computed {
            a.size = Some(f().len() as u64);
        }
        Ok(a)
    }
}

/// An open file's inode, its function if computed, and the change opening made.
type Opened = (u64, Option<Computed>, Option<MemChange>);

/// An open file: it keeps its inode through renames and removal.
struct MemFile {
    fs: Arc<Shared>,
    ino: u64,
    /// The path at open, for the change reports.
    path: String,
    /// A computed file's one evaluation.
    snapshot: Option<Vec<u8>>,
}

impl FsFile for MemFile {
    fn caps(&self) -> FileCaps {
        FileCaps {
            write: self.snapshot.is_none(),
            getattr: true,
            setattr: true,
        }
    }

    fn read(&self, offset: u64, len: u32) -> Result<Vec<u8>, FsError> {
        if let Some(b) = &self.snapshot {
            return Ok(slice(b, offset, len));
        }
        // A file the host made computed after this open: evaluated per read, as Node.
        let bytes = self.fs.with(|s| match &s.tree.node(self.ino)?.body {
            Body::File {
                computed: Some(f), ..
            } => Ok(Bytes::Later(f.clone())),
            Body::File { data, .. } => Ok(Bytes::Now(slice(data, offset, len))),
            _ => Err(FsError::of(Errno::Eisdir)),
        })?;
        Ok(match bytes {
            Bytes::Now(b) => b,
            Bytes::Later(f) => slice(&f(), offset, len),
        })
    }

    fn write(&self, offset: u64, data: &[u8]) -> Result<u32, FsError> {
        if self.snapshot.is_some() {
            return Err(FsError::of(Errno::Eacces));
        }
        self.fs.edit(|t| {
            t.write(self.ino, offset, data)?;
            let n = u32::try_from(data.len()).unwrap_or(u32::MAX);
            Ok((n, MemChange::new(ChangeKind::Write, &self.path)))
        })
    }

    fn getattr(&self) -> Result<FsAttr, FsError> {
        let (mut a, computed) = self.fs.with(|s| {
            let n = s.tree.node(self.ino)?;
            Ok::<_, FsError>((n.attr(self.ino), n.computed()))
        })?;
        match (&self.snapshot, computed) {
            (Some(b), _) => a.size = Some(b.len() as u64),
            (None, Some(f)) => a.size = Some(f().len() as u64),
            (None, None) => {}
        }
        Ok(a)
    }

    fn setattr(&self, attr: &FsSetAttr) -> Result<(), FsError> {
        // Node reports a computed file's setattr as setattr, whatever it set.
        let kind = match (&self.snapshot, attr.size) {
            (None, Some(_)) => ChangeKind::Truncate,
            _ => ChangeKind::Setattr,
        };
        self.fs.edit(|t| {
            t.setattr(self.ino, attr)?;
            Ok(((), MemChange::new(kind, &self.path)))
        })
    }
}

impl Drop for MemFile {
    fn drop(&mut self) {
        self.fs.with(|s| s.tree.close(self.ino));
    }
}

/// `[offset, offset + len)` of `b`, cut at its end.
fn slice(b: &[u8], offset: u64, len: u32) -> Vec<u8> {
    let start = usize::try_from(offset).unwrap_or(usize::MAX).min(b.len());
    let end = start.saturating_add(len as usize).min(b.len());
    b.get(start..end).unwrap_or_default().to_vec()
}

/// A file's bytes, or the function to evaluate outside the lock.
enum Bytes {
    Now(Vec<u8>),
    Later(Computed),
}

impl Bytes {
    fn get(self) -> Vec<u8> {
        match self {
            Bytes::Now(b) => b,
            Bytes::Later(f) => f(),
        }
    }
}

enum Content {
    Data(Vec<u8>),
    Computed(Computed),
}

enum Body {
    /// `room` is the length of Node's buffer (it grows by doubling), for statfs.
    File {
        data: Vec<u8>,
        room: usize,
        computed: Option<Computed>,
    },
    Dir(Children),
    Link(String),
}

/// One inode; its times are stamped where Node's `Date.now()` stamps them.
struct Node {
    body: Body,
    mode: u32,
    uid: u32,
    gid: u32,
    atime: SystemTime,
    mtime: SystemTime,
    ctime: SystemTime,
    version: u32,
    nlink: u64,
    /// Open files on this inode; an unlinked one is freed at the last close.
    opens: u32,
    linked: bool,
}

impl Node {
    fn new(body: Body, mode: u32) -> Node {
        let nlink = if matches!(body, Body::Dir(_)) { 2 } else { 1 };
        let now = SystemTime::now();
        Node {
            body,
            mode,
            uid: OWNER,
            gid: OWNER,
            atime: now,
            mtime: now,
            ctime: now,
            version: 1,
            nlink,
            opens: 0,
            linked: true,
        }
    }

    fn file(data: Vec<u8>, computed: Option<Computed>, mode: u32) -> Node {
        let room = data.len();
        Node::new(
            Body::File {
                data,
                room,
                computed,
            },
            mode,
        )
    }

    fn kind(&self) -> FileKind {
        match self.body {
            Body::File { .. } => FileKind::File,
            Body::Dir(_) => FileKind::Dir,
            Body::Link(_) => FileKind::Symlink,
        }
    }

    fn children(&self) -> Option<&Children> {
        match &self.body {
            Body::Dir(ch) => Some(ch),
            _ => None,
        }
    }

    fn computed(&self) -> Option<Computed> {
        match &self.body {
            Body::File { computed, .. } => computed.clone(),
            _ => None,
        }
    }

    /// Node's `#changed` and `#touchDir`: new mtime, ctime and version.
    fn changed(&mut self) {
        self.mtime = SystemTime::now();
        self.ctime = self.mtime;
        self.version = bump(self.version);
    }

    /// The attributes; a computed file's size is the caller's to fill.
    fn attr(&self, ino: u64) -> FsAttr {
        let (size, version) = match &self.body {
            Body::File { data, computed, .. } => (
                data.len() as u64,
                if computed.is_some() { 0 } else { self.version },
            ),
            Body::Dir(_) => (4096, self.version),
            Body::Link(target) => (target.len() as u64, self.version),
        };
        FsAttr {
            kind: self.kind(),
            mode: Some(self.mode),
            size: Some(size),
            uid: Some(self.uid),
            gid: Some(self.gid),
            nlink: Some(self.nlink),
            atime: Some(self.atime),
            mtime: Some(self.mtime),
            ctime: Some(self.ctime),
            ino: Some(ino),
            dev: None,
            version: Some(version),
        }
    }
}

/// 0 means "computed", so a version that wraps skips it.
fn bump(v: u32) -> u32 {
    v.wrapping_add(1).max(1)
}

/// A directory's entries in insertion order, as Node's `Map`.
#[derive(Default)]
struct Children {
    seq_of: HashMap<String, u64>,
    order: BTreeMap<u64, (String, u64)>,
}

impl Children {
    fn get(&self, name: &str) -> Option<u64> {
        let seq = self.seq_of.get(name)?;
        self.order.get(seq).map(|(_, ino)| *ino)
    }

    /// The bytes of a name it did not hold.
    fn insert(&mut self, seq: u64, name: &str, ino: u64) -> u64 {
        let old = self.seq_of.insert(name.to_string(), seq);
        if let Some(old) = old {
            self.order.remove(&old);
        }
        self.order.insert(seq, (name.to_string(), ino));
        if old.is_some() { 0 } else { name.len() as u64 }
    }

    /// The bytes of the name it removed.
    fn remove(&mut self, name: &str) -> u64 {
        let Some(seq) = self.seq_of.remove(name) else {
            return 0;
        };
        self.order.remove(&seq);
        name.len() as u64
    }

    fn name_bytes(&self) -> u64 {
        self.seq_of.keys().map(|n| n.len() as u64).sum()
    }

    fn is_empty(&self) -> bool {
        self.seq_of.is_empty()
    }

    fn iter(&self) -> impl Iterator<Item = (&str, u64)> {
        self.order.values().map(|(name, ino)| (name.as_str(), *ino))
    }
}

/// The inodes by number; a path is walked from the root's entries.
struct Tree {
    nodes: HashMap<u64, Node>,
    next_ino: u64,
    next_seq: u64,
    /// Functions of freed or replaced computed files, dropped after the lock.
    trash: Vec<Computed>,
    /// Bytes held (file data, names, link targets, `NODE` per inode), and the most it may be.
    used: u64,
    cap: Option<u64>,
}

impl Default for Tree {
    fn default() -> Tree {
        let root = Node::new(Body::Dir(Children::default()), 0o755);
        Tree {
            nodes: HashMap::from([(ROOT, root)]),
            next_ino: ROOT + 1,
            next_seq: 0,
            trash: Vec::new(),
            used: 0,
            cap: None,
        }
    }
}

fn parts(path: &str) -> impl Iterator<Item = &str> {
    path.split('/').filter(|p| !p.is_empty() && *p != ".")
}

fn check_name(name: &str, path: &str) -> Result<(), FsError> {
    if name.is_empty() || name == ".." || name.contains('\0') {
        return Err(FsError::new(Errno::Einval, format!("bad name in {path:?}")));
    }
    Ok(())
}

/// An inode an entry names is not there: a bug here, not the caller's.
fn lost() -> FsError {
    FsError::unexpected("memfs: an inode is missing")
}

fn too_big(size: u64) -> FsError {
    FsError::unexpected(format!("memfs: cannot hold {size} bytes"))
}

fn no_space() -> FsError {
    FsError::new(Errno::Enospc, "memfs: past its capacity")
}

/// What an inode costs besides its data, names and link target.
const NODE: u64 = 64;

/// The bytes a node holds, as `used` counts them.
fn node_bytes(body: &Body) -> u64 {
    NODE + match body {
        Body::File { data, .. } => data.len() as u64,
        Body::Link(target) => target.len() as u64,
        Body::Dir(_) => 0,
    }
}

/// Makes room for `size` bytes; `room` follows Node's buffer (doubling, at least 4096).
fn grow(data: &mut Vec<u8>, room: &mut usize, size: u64) -> Result<usize, FsError> {
    let n = usize::try_from(size).map_err(|_| too_big(size))?;
    if n > *room {
        *room = n.max(room.saturating_mul(2)).max(4096);
    }
    if n > data.len() {
        data.try_reserve(n - data.len())
            .map_err(|_| too_big(size))?;
    }
    Ok(n)
}

impl Tree {
    /// The bytes held once a file of `old` bytes has `new`: ENOSPC when it grows past the capacity.
    fn room(&self, old: usize, new: u64) -> Result<u64, FsError> {
        let used = self.used.saturating_sub(old as u64).saturating_add(new);
        match self.cap {
            Some(cap) if new > old as u64 && used > cap => Err(no_space()),
            _ => Ok(used),
        }
    }

    /// ENOSPC when `more` bytes would pass the capacity.
    fn fits(&self, more: u64) -> Result<(), FsError> {
        match self.cap {
            Some(cap) if more > 0 && self.used.saturating_add(more) > cap => Err(no_space()),
            _ => Ok(()),
        }
    }

    fn node(&self, ino: u64) -> Result<&Node, FsError> {
        self.nodes.get(&ino).ok_or_else(lost)
    }

    fn node_mut(&mut self, ino: u64) -> Result<&mut Node, FsError> {
        self.nodes.get_mut(&ino).ok_or_else(lost)
    }

    fn add(&mut self, node: Node) -> u64 {
        let ino = self.next_ino;
        self.next_ino += 1;
        self.used += node_bytes(&node.body);
        self.nodes.insert(ino, node);
        ino
    }

    fn lookup(&self, path: &str) -> Result<u64, FsError> {
        let mut ino = ROOT;
        for part in parts(path) {
            let ch = self
                .node(ino)?
                .children()
                .ok_or_else(|| FsError::new(Errno::Enotdir, path))?;
            ino = ch
                .get(part)
                .ok_or_else(|| FsError::new(Errno::Enoent, path))?;
        }
        Ok(ino)
    }

    /// The directory that holds `path`'s last name, and that name.
    fn dir_of<'p>(&self, path: &'p str) -> Result<(u64, &'p str), FsError> {
        let p: Vec<&str> = parts(path).collect();
        let Some((name, up)) = p.split_last() else {
            return Err(FsError::new(Errno::Ebusy, "the root"));
        };
        check_name(name, path)?;
        let dir = self.lookup(&up.join("/"))?;
        if self.node(dir)?.children().is_none() {
            return Err(FsError::new(Errno::Enotdir, path));
        }
        Ok((dir, name))
    }

    /// `dir_of` for a name that must not exist yet.
    fn new_entry<'p>(&self, path: &'p str) -> Result<(u64, &'p str), FsError> {
        let (dir, name) = self.dir_of(path)?;
        if self.child(dir, name)?.is_some() {
            return Err(FsError::new(Errno::Eexist, path));
        }
        Ok((dir, name))
    }

    fn child(&self, dir: u64, name: &str) -> Result<Option<u64>, FsError> {
        Ok(self.node(dir)?.children().ok_or_else(lost)?.get(name))
    }

    fn link(&mut self, dir: u64, name: &str, ino: u64) -> Result<(), FsError> {
        let seq = self.next_seq;
        self.next_seq += 1;
        let more = match &mut self.node_mut(dir)?.body {
            Body::Dir(ch) => ch.insert(seq, name, ino),
            _ => return Err(lost()),
        };
        self.used += more;
        Ok(())
    }

    /// Node's `#unlinkNode`: the entry goes, and the inode with it unless open.
    fn unlink(&mut self, dir: u64, name: &str, ino: u64) -> Result<(), FsError> {
        let is_dir = self.node(ino)?.children().is_some();
        let d = self.node_mut(dir)?;
        let freed = match &mut d.body {
            Body::Dir(ch) => ch.remove(name),
            _ => 0,
        };
        if is_dir {
            d.nlink = d.nlink.saturating_sub(1);
        }
        d.changed();
        let n = self.node_mut(ino)?;
        n.nlink = n.nlink.saturating_sub(1);
        n.ctime = SystemTime::now();
        self.used = self.used.saturating_sub(freed);
        self.detach(ino);
        Ok(())
    }

    /// Marks `ino` and what is below it unlinked, and frees each that is not open.
    fn detach(&mut self, ino: u64) {
        let mut stack = vec![ino];
        while let Some(i) = stack.pop() {
            let Some(n) = self.nodes.get_mut(&i) else {
                continue;
            };
            n.linked = false;
            if n.opens > 0 {
                continue;
            }
            let Some(body) = self.nodes.remove(&i).map(|n| n.body) else {
                continue;
            };
            self.used = self.used.saturating_sub(node_bytes(&body));
            match body {
                Body::Dir(ch) => {
                    self.used = self.used.saturating_sub(ch.name_bytes());
                    stack.extend(ch.iter().map(|(_, c)| c));
                }
                Body::File { computed, .. } => self.trash.extend(computed),
                Body::Link(_) => {}
            }
        }
    }

    fn close(&mut self, ino: u64) {
        let Some(n) = self.nodes.get_mut(&ino) else {
            return;
        };
        n.opens = n.opens.saturating_sub(1);
        if !n.linked {
            self.detach(ino);
        }
    }

    fn make_parents(&mut self, path: &str) -> Result<(), FsError> {
        let p: Vec<&str> = parts(path).collect();
        if let Some((_, up)) = p.split_last()
            && !up.is_empty()
        {
            self.mkdirp(&up.join("/"))?;
        }
        Ok(())
    }

    fn mkdirp(&mut self, path: &str) -> Result<(), FsError> {
        let mut ino = ROOT;
        let mut cur = String::new();
        for part in parts(path) {
            check_name(part, path)?;
            cur.push('/');
            cur.push_str(part);
            match self.child(ino, part)? {
                Some(c) if self.node(c)?.children().is_some() => ino = c,
                Some(_) => return Err(FsError::new(Errno::Enotdir, cur)),
                None => {
                    self.fits(NODE + part.len() as u64)?;
                    let c = self.add(Node::new(Body::Dir(Children::default()), 0o755));
                    self.link(ino, part, c)?;
                    let d = self.node_mut(ino)?;
                    d.nlink += 1;
                    d.changed();
                    ino = c;
                }
            }
        }
        Ok(())
    }

    fn write_file(&mut self, path: &str, content: Content) -> Result<(), FsError> {
        self.make_parents(path)?;
        let (dir, name) = self.dir_of(path)?;
        let old = self.child(dir, name)?;
        let len = match &content {
            Content::Data(d) => d.len() as u64,
            Content::Computed(_) => 0,
        };
        let kept = match old.map(|o| self.node(o)).transpose()?.map(|n| &n.body) {
            Some(Body::File { data, .. }) => Some(data.len()),
            _ => None,
        };
        let used = self.room(kept.unwrap_or(0), len)?;
        if kept.is_none() {
            self.fits(NODE + name.len() as u64 + len)?;
        }
        let mut mode = 0o644;
        if let Some(o) = old {
            let n = self.node_mut(o)?;
            mode = n.mode;
            match &mut n.body {
                Body::Dir(_) => return Err(FsError::new(Errno::Eisdir, path)),
                Body::File {
                    data,
                    room,
                    computed,
                } => {
                    // Keep the inode (its number, links, open files): the host changed its data.
                    let (d, f) = match content {
                        Content::Data(d) => (d, None),
                        Content::Computed(f) => (Vec::new(), Some(f)),
                    };
                    *room = d.len();
                    *data = d;
                    let replaced = mem::replace(computed, f);
                    n.changed();
                    self.trash.extend(replaced);
                    self.used = used;
                    return Ok(());
                }
                Body::Link(_) => {}
            }
        }
        let node = match content {
            Content::Data(d) => Node::file(d, None, mode),
            Content::Computed(f) => Node::file(Vec::new(), Some(f), mode),
        };
        let ino = self.add(node);
        if let Some(o) = old {
            self.unlink(dir, name, o)?;
        }
        self.link(dir, name, ino)?;
        self.node_mut(dir)?.changed();
        Ok(())
    }

    fn write_link(&mut self, path: &str, target: &str) -> Result<(), FsError> {
        self.make_parents(path)?;
        let (dir, name) = self.dir_of(path)?;
        let old = self.child(dir, name)?;
        if let Some(o) = old
            && self.node(o)?.children().is_some()
        {
            return Err(FsError::new(Errno::Eisdir, path));
        }
        self.fits(NODE + (name.len() + target.len()) as u64)?;
        if let Some(o) = old {
            self.unlink(dir, name, o)?;
        }
        let ino = self.add(Node::new(Body::Link(target.to_string()), 0o777));
        self.link(dir, name, ino)?;
        self.node_mut(dir)?.changed();
        Ok(())
    }

    fn rm(&mut self, path: &str, opts: RmOptions) -> Result<(), FsError> {
        let (dir, name) = match self.dir_of(path) {
            Ok(d) => d,
            Err(e) if opts.force && e.errno == Errno::Enoent => return Ok(()),
            Err(e) => return Err(e),
        };
        let Some(ino) = self.child(dir, name)? else {
            if opts.force {
                return Ok(());
            }
            return Err(FsError::new(Errno::Enoent, path));
        };
        if self.node(ino)?.children().is_some_and(|c| !c.is_empty()) && !opts.recursive {
            return Err(FsError::new(Errno::Enotempty, path));
        }
        self.unlink(dir, name, ino)
    }

    fn rename(&mut self, from: &str, to: &str) -> Result<(), FsError> {
        let (adir, aname) = self.dir_of(from)?;
        let (bdir, bname) = self.dir_of(to)?;
        let ino = self
            .child(adir, aname)?
            .ok_or_else(|| FsError::new(Errno::Enoent, from))?;
        let is_dir = self.node(ino)?.children().is_some();
        if is_dir {
            // Not into itself: no directory on the way to `to` may be the one moved.
            let up: Vec<&str> = parts(to).collect();
            let mut p = ROOT;
            for part in up.split_last().map_or(&[][..], |(_, up)| up) {
                if p == ino {
                    break;
                }
                p = self.child(p, part)?.ok_or_else(lost)?;
            }
            if p == ino {
                return Err(FsError::new(Errno::Einval, format!("{from} into itself")));
            }
        }
        let old = self.child(bdir, bname)?;
        if old == Some(ino) {
            return Ok(());
        }
        self.fits((bname.len() as u64).saturating_sub(aname.len() as u64))?;
        if let Some(o) = old {
            let on = self.node(o)?;
            let old_dir = on.children().is_some();
            if old_dir && !is_dir {
                return Err(FsError::new(Errno::Eisdir, to));
            }
            if !old_dir && is_dir {
                return Err(FsError::new(Errno::Enotdir, to));
            }
            if on.children().is_some_and(|c| !c.is_empty()) {
                return Err(FsError::new(Errno::Enotempty, to));
            }
            self.unlink(bdir, bname, o)?;
        }
        if let Body::Dir(ch) = &mut self.node_mut(adir)?.body {
            let freed = ch.remove(aname);
            self.used = self.used.saturating_sub(freed);
        }
        self.link(bdir, bname, ino)?;
        if is_dir && adir != bdir {
            let a = self.node_mut(adir)?;
            a.nlink = a.nlink.saturating_sub(1);
            self.node_mut(bdir)?.nlink += 1;
        }
        self.node_mut(ino)?.ctime = SystemTime::now();
        self.node_mut(adir)?.changed();
        if bdir != adir {
            self.node_mut(bdir)?.changed();
        }
        Ok(())
    }

    fn open(&mut self, path: &str, flags: FsOpenFlags) -> Result<Opened, FsError> {
        let ino = self.lookup(path)?;
        let n = self.node(ino)?;
        if !matches!(n.body, Body::File { .. }) {
            return Err(FsError::new(Errno::Eisdir, path));
        }
        let computed = n.computed();
        if flags.write && computed.is_some() {
            return Err(FsError::new(Errno::Eacces, path));
        }
        let mut change = None;
        if flags.truncate {
            self.truncate(ino, 0)?;
            change = Some(MemChange::new(ChangeKind::Truncate, path));
        }
        self.node_mut(ino)?.opens += 1;
        Ok((ino, computed, change))
    }

    fn create(&mut self, path: &str, mode: u32) -> Result<Opened, FsError> {
        let (dir, name) = self.new_entry(path)?;
        self.fits(NODE + name.len() as u64)?;
        let ino = self.add(Node::file(Vec::new(), None, mode & 0o7777));
        self.link(dir, name, ino)?;
        self.node_mut(dir)?.changed();
        self.node_mut(ino)?.opens += 1;
        Ok((ino, None, Some(MemChange::new(ChangeKind::Create, path))))
    }

    fn truncate(&mut self, ino: u64, size: u64) -> Result<(), FsError> {
        let old = match &self.node(ino)?.body {
            Body::Dir(_) => return Err(FsError::of(Errno::Eisdir)),
            Body::Link(_) => return Err(FsError::of(Errno::Einval)),
            Body::File {
                computed: Some(_), ..
            } => return Err(FsError::of(Errno::Eacces)),
            Body::File { data, .. } => data.len(),
        };
        let used = self.room(old, size)?;
        let n = self.node_mut(ino)?;
        if let Body::File { data, room, .. } = &mut n.body {
            if size > data.len() as u64 {
                let len = grow(data, room, size)?;
                data.resize(len, 0);
            } else {
                data.truncate(size as usize);
            }
        }
        n.changed();
        self.used = used;
        Ok(())
    }

    fn write(&mut self, ino: u64, offset: u64, bytes: &[u8]) -> Result<(), FsError> {
        let old = match &self.node(ino)?.body {
            Body::File {
                computed: Some(_), ..
            } => return Err(FsError::of(Errno::Eacces)),
            Body::File { data, .. } => data.len(),
            _ => return Err(FsError::of(Errno::Eisdir)),
        };
        let end = offset
            .checked_add(bytes.len() as u64)
            .ok_or_else(|| too_big(u64::MAX))?;
        let used = self.room(old, end.max(old as u64))?;
        let n = self.node_mut(ino)?;
        if let Body::File { data, room, .. } = &mut n.body {
            let end = grow(data, room, end)?;
            let start = end - bytes.len();
            if data.len() < end {
                data.resize(end, 0);
            }
            data[start..end].copy_from_slice(bytes);
        }
        n.changed();
        self.used = used;
        Ok(())
    }

    /// Node's `#setattr`; a size goes first, and its error changes nothing.
    fn setattr(&mut self, ino: u64, attr: &FsSetAttr) -> Result<(), FsError> {
        if let Some(size) = attr.size {
            self.truncate(ino, size)?;
        }
        let n = self.node_mut(ino)?;
        if let Some(mode) = attr.mode {
            n.mode = mode & 0o7777;
        }
        if let Some(uid) = attr.uid {
            n.uid = uid;
        }
        if let Some(gid) = attr.gid {
            n.gid = gid;
        }
        if let Some(t) = attr.atime {
            n.atime = t;
        }
        if let Some(t) = attr.mtime {
            n.mtime = t;
            n.version = bump(n.version);
        }
        n.ctime = SystemTime::now();
        Ok(())
    }

    /// Node's `MemoryFs.statfs`: its file count and buffer bytes, with room to spare.
    fn statfs(&self) -> FsStatFs {
        let (mut files, mut bytes) = (0u64, 0u64);
        let mut stack = vec![ROOT];
        while let Some(ino) = stack.pop() {
            let Some(n) = self.nodes.get(&ino) else {
                continue;
            };
            files += 1;
            match &n.body {
                Body::File { room, .. } => bytes += *room as u64,
                Body::Dir(ch) => stack.extend(ch.iter().map(|(_, c)| c)),
                Body::Link(_) => {}
            }
        }
        let used = bytes.div_ceil(4096);
        let mut blocks = (1u64 << 18).max(used.saturating_mul(2));
        let mut bfree = blocks - used;
        if let Some(cap) = self.cap {
            blocks = cap.div_ceil(4096);
            bfree = blocks.saturating_sub(self.used.div_ceil(4096));
        }
        let inodes = (1u64 << 16).max(files.saturating_mul(2));
        FsStatFs {
            bsize: Some(4096),
            blocks: Some(blocks),
            bfree: Some(bfree),
            files: Some(inodes),
            ffree: Some(inodes - files),
            ..FsStatFs::default()
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicU32, Ordering};

    fn rw() -> FsOpenFlags {
        FsOpenFlags {
            read: true,
            write: true,
            ..Default::default()
        }
    }

    fn ro() -> FsOpenFlags {
        FsOpenFlags {
            read: true,
            ..Default::default()
        }
    }

    #[test]
    fn host_api_tree_computed_files_rm_mv_list_stat() {
        // 9p.test.ts:983
        let fs = MemFs::new();
        let n = Arc::new(AtomicU32::new(0));
        fs.write_file("/a.txt", "a").unwrap();
        fs.write_file("/bin", vec![1u8, 2]).unwrap();
        fs.write_file("/dir/sub/x", "x").unwrap();
        let c = n.clone();
        fs.write_computed("/count", move || {
            (c.fetch_add(1, Ordering::SeqCst) + 1)
                .to_string()
                .into_bytes()
        })
        .unwrap();
        assert_eq!(fs.list("/"), ["a.txt", "bin", "dir", "count"]);
        let mut names = fs.list("/");
        names.sort();
        assert_eq!(names, ["a.txt", "bin", "count", "dir"]);
        assert!(fs.list("/none").is_empty());
        assert_eq!(fs.read_file("/dir/sub/x").unwrap(), b"x");
        assert_eq!(fs.read_file("/bin").unwrap(), [1, 2]);
        assert_eq!(fs.read_file("/count").unwrap(), b"1");
        assert_eq!(Fs::getattr(&fs, "/count").unwrap().version, Some(0));
        let ino = fs.stat("/a.txt").unwrap().ino;
        let v = fs.stat("/a.txt").unwrap().version.unwrap();
        fs.write_file("/a.txt", "changed").unwrap();
        assert_eq!(fs.stat("/a.txt").unwrap().ino, ino);
        assert!(fs.stat("/a.txt").unwrap().version.unwrap() > v);
        fs.write_file("/new/deep/file", "made parents").unwrap();
        assert_eq!(fs.read_file("/new/deep/file").unwrap(), b"made parents");
        fs.mv("/new", "/moved").unwrap();
        assert!(!fs.exists("/new"));
        assert_eq!(
            fs.rm("/moved", RmOptions::default()).unwrap_err().errno,
            Errno::Enotempty
        );
        let recursive = RmOptions {
            recursive: true,
            ..Default::default()
        };
        fs.rm("/moved", recursive).unwrap();
        let force = RmOptions {
            force: true,
            ..Default::default()
        };
        fs.rm("/nope", force).unwrap();
        assert_eq!(
            fs.rm("/nope", RmOptions::default()).unwrap_err().errno,
            Errno::Enoent
        );
        fs.write_link("/l", "a.txt").unwrap();
        assert_eq!(fs.readlink("/l").unwrap(), "a.txt");
        let e = Fs::rename(&fs, "/dir", "/dir/sub/inside").unwrap_err();
        assert_eq!(e.errno, Errno::Einval);
        assert!(e.message.contains("into itself"), "{e}");
    }

    #[test]
    fn guest_changes_are_reported_outside_the_lock() {
        let fs = MemFs::new();
        let seen = Arc::new(Mutex::new(Vec::<(MemChange, Vec<String>)>::new()));
        let (back, out) = (fs.clone(), seen.clone());
        // list() takes the lock: under it, this listener would deadlock.
        let id = fs.on_change(move |c| out.lock().unwrap().push((c.clone(), back.list("/"))));
        fs.write_file("/host.txt", "h").unwrap();
        fs.mkdirp("/hd").unwrap();
        fs.write_link("/hl", "host.txt").unwrap();
        fs.mv("/hl", "/hl2").unwrap();
        fs.rm("/hl2", RmOptions::default()).unwrap();
        assert!(
            seen.lock().unwrap().is_empty(),
            "the host API reports nothing"
        );

        let f = fs.create("/f.txt", 0o644).unwrap();
        assert_eq!(f.write(0, b"x").unwrap(), 1);
        fs.mkdir("/d", 0o755).unwrap();
        fs.symlink("/l", "f.txt").unwrap();
        fs.remove("/l", false).unwrap();
        fs.rename("/f.txt", "/g.txt").unwrap();
        let size = FsSetAttr {
            size: Some(0),
            ..Default::default()
        };
        Fs::setattr(&fs, "/g.txt", &size).unwrap();
        drop(f);

        let change = |kind, path: &str, to: Option<&str>| MemChange {
            kind,
            path: path.to_string(),
            to: to.map(str::to_string),
        };
        let got = seen.lock().unwrap().clone();
        let kinds: Vec<MemChange> = got.iter().map(|(c, _)| c.clone()).collect();
        assert_eq!(
            kinds,
            [
                change(ChangeKind::Create, "/f.txt", None),
                change(ChangeKind::Write, "/f.txt", None),
                change(ChangeKind::Mkdir, "/d", None),
                change(ChangeKind::Symlink, "/l", Some("f.txt")),
                change(ChangeKind::Remove, "/l", None),
                change(ChangeKind::Rename, "/f.txt", Some("/g.txt")),
                change(ChangeKind::Truncate, "/g.txt", None),
            ]
        );
        assert!(got[0].1.contains(&"f.txt".to_string()), "after the change");
        assert!(got[5].1.contains(&"g.txt".to_string()));

        fs.off_change(id);
        fs.mkdir("/e", 0o755).unwrap();
        assert_eq!(seen.lock().unwrap().len(), 7, "nothing after off_change");
    }

    #[test]
    fn a_computed_file_runs_once_per_open_outside_the_lock() {
        let fs = MemFs::new();
        fs.write_file("/x", "").unwrap();
        let calls = Arc::new(AtomicU32::new(0));
        let (back, c) = (fs.clone(), calls.clone());
        fs.write_computed("/c", move || {
            // exists() takes the lock: under it, this would deadlock.
            assert!(back.exists("/x"));
            format!("v{}", c.fetch_add(1, Ordering::SeqCst) + 1).into_bytes()
        })
        .unwrap();
        let a = fs.open("/c", ro()).unwrap();
        assert_eq!(calls.load(Ordering::SeqCst), 1);
        let b = fs.open("/c", ro()).unwrap();
        assert_eq!(calls.load(Ordering::SeqCst), 2);
        assert_eq!(a.read(0, 100).unwrap(), b"v1");
        assert_eq!(a.read(1, 100).unwrap(), b"1");
        let attr = a.getattr().unwrap();
        assert_eq!((attr.size, attr.version), (Some(2), Some(0)));
        assert_eq!(b.read(0, 100).unwrap(), b"v2");
        assert_eq!(
            calls.load(Ordering::SeqCst),
            2,
            "reads and getattr evaluate nothing"
        );
        assert_eq!(
            a.caps(),
            FileCaps {
                write: false,
                getattr: true,
                setattr: true
            }
        );
        assert_eq!(fs.open("/c", rw()).err().unwrap().errno, Errno::Eacces);
        assert_eq!(calls.load(Ordering::SeqCst), 2);
        drop((a, b));
        fs.rm("/c", RmOptions::default()).unwrap();
    }

    #[test]
    fn an_open_file_survives_rename_and_remove() {
        let fs = MemFs::new();
        fs.write_file("/f.txt", "abc").unwrap();
        let f = fs.open("/f.txt", rw()).unwrap();
        assert_eq!(
            f.caps(),
            FileCaps {
                write: true,
                getattr: true,
                setattr: true
            }
        );
        fs.rename("/f.txt", "/g.txt").unwrap();
        fs.remove("/g.txt", false).unwrap();
        assert!(!fs.exists("/g.txt"));
        assert_eq!(f.write(3, b"def").unwrap(), 3);
        assert_eq!(f.read(0, 100).unwrap(), b"abcdef");
        let size = FsSetAttr {
            size: Some(2),
            ..Default::default()
        };
        f.setattr(&size).unwrap();
        assert_eq!(f.read(0, 100).unwrap(), b"ab");
        assert_eq!(f.getattr().unwrap().size, Some(2));
        drop(f);
        assert_eq!(
            fs.0.with(|s| s.tree.nodes.len()),
            1,
            "only the root is left"
        );
    }

    #[test]
    fn times_change_only_when_the_file_changes() {
        let fs = MemFs::new();
        let f = fs.create("/t.txt", 0o644).unwrap();
        f.write(0, b"one").unwrap();
        let a = Fs::getattr(&fs, "/t.txt").unwrap();
        std::thread::sleep(std::time::Duration::from_millis(20));
        let b = Fs::getattr(&fs, "/t.txt").unwrap();
        assert!(a.mtime.is_some(), "a stamped mtime");
        assert_eq!(a.mtime, b.mtime, "no change, no new time");
        f.write(3, b"two").unwrap();
        let c = Fs::getattr(&fs, "/t.txt").unwrap();
        assert!(c.mtime >= a.mtime);
        assert!(c.ctime.is_some());
        let given = SystemTime::UNIX_EPOCH + std::time::Duration::from_secs(1_000_000);
        let set = FsSetAttr {
            mtime: Some(given),
            ..Default::default()
        };
        Fs::setattr(&fs, "/t.txt", &set).unwrap();
        assert_eq!(Fs::getattr(&fs, "/t.txt").unwrap().mtime, Some(given));
    }

    #[test]
    fn names_and_link_targets_count_against_the_capacity() {
        let fs = MemFs::with_capacity(1 << 20);
        let target = "t".repeat(4_000);
        let mut made = 0;
        let e = loop {
            assert!(made < 10_000, "no bound on the links");
            match Fs::symlink(&fs, &format!("/l{made}"), &target) {
                Ok(()) => made += 1,
                Err(e) => break e.errno,
            }
        };
        assert_eq!((e, made), (Errno::Enospc, 257));
        Fs::remove(&fs, "/l0", false).unwrap();
        Fs::symlink(&fs, "/l0", &target).unwrap();
        // Every path that adds or frees a node or a name gives back what it took.
        Fs::mkdir(&fs, "/d", 0o755).unwrap();
        drop(Fs::create(&fs, "/d/f", 0o644).unwrap());
        fs.write_file("/d/g", "data").unwrap();
        fs.write_link("/d/g", "/elsewhere").unwrap();
        Fs::rename(&fs, "/d/f", "/d/a-longer-name").unwrap();
        fs.mkdirp("/x/y/z").unwrap();
        for i in 0..made {
            Fs::remove(&fs, &format!("/l{i}"), false).unwrap();
        }
        for p in ["/d", "/x"] {
            let all = RmOptions {
                recursive: true,
                force: false,
            };
            fs.rm(p, all).unwrap();
        }
        assert_eq!(fs.0.with(|s| s.tree.used), 0);
    }

    #[test]
    fn a_size_past_the_capacity_answers_enospc_and_allocates_nothing() {
        const MIB: u64 = 1 << 20;
        // An inode and its one-letter name.
        const META: u64 = NODE + 1;
        let fs = MemFs::with_capacity(MIB);
        fs.write_file("/f", "").unwrap();
        let t = std::time::Instant::now();
        let huge = FsSetAttr {
            size: Some(1 << 32),
            ..Default::default()
        };
        let e = Fs::setattr(&fs, "/f", &huge).map_err(|e| e.errno);
        assert_eq!(
            (e, t.elapsed() < std::time::Duration::from_millis(100)),
            (Err(Errno::Enospc), true)
        );
        let f = fs.open("/f", rw()).unwrap();
        assert_eq!(
            f.write(1 << 32, b"x").map_err(|e| e.errno),
            Err(Errno::Enospc)
        );
        assert_eq!(f.setattr(&huge).map_err(|e| e.errno), Err(Errno::Enospc));
        assert_eq!(fs.stat("/f").unwrap().size, Some(0), "nothing changed");
        // Truncation and writes at an offset count up to the capacity, not past it.
        let half = FsSetAttr {
            size: Some(MIB / 2),
            ..Default::default()
        };
        f.setattr(&half).unwrap();
        let g = fs.create("/g", 0o644).unwrap();
        assert_eq!(g.write(MIB / 2 - 1 - 2 * META, b"y").unwrap(), 1);
        assert_eq!(
            g.write(MIB / 2 - 2 * META, b"z").map_err(|e| e.errno),
            Err(Errno::Enospc)
        );
        let e = fs.write_file("/h", "too much").map_err(|e| e.errno);
        assert_eq!(e, Err(Errno::Enospc), "the host's writes count too");
        // A smaller file, a removal and a freed inode give the room back.
        f.setattr(&FsSetAttr {
            size: Some(0),
            ..Default::default()
        })
        .unwrap();
        fs.write_file("/h", vec![1u8; (MIB / 2 - META) as usize])
            .unwrap();
        fs.rm("/h", RmOptions::default()).unwrap();
        fs.remove("/g", false).unwrap();
        assert_eq!(
            g.write(MIB, b"!").map_err(|e| e.errno),
            Err(Errno::Enospc),
            "still open"
        );
        drop(g);
        fs.write_file("/h", vec![1u8; (MIB - 2 * META) as usize])
            .unwrap();
        let s = Fs::statfs(&fs).unwrap();
        assert_eq!((s.blocks, s.bfree), (Some(MIB / 4096), Some(0)));
        // Without a capacity, as Node.
        let open = MemFs::new();
        open.write_file("/big", vec![0u8; 2 * MIB as usize])
            .unwrap();
        assert_eq!(Fs::statfs(&open).unwrap().blocks, Some(1 << 18));
    }
}
