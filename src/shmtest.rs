// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! A kernel's kwshm driver on a thread with a test memory: it owns a `ShmDevice`, answers the
//! host's requests as `drivers/misc/kwshm.c` does, and keeps its files in pages of that memory.

use std::collections::HashMap;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering::SeqCst};
use std::sync::mpsc::{self, Receiver, Sender};
use std::sync::{Arc, Mutex};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

use crate::mem::GuestMem;
use crate::shm::{
    FLAG_GUEST, FLAG_WRITABLE, OP_CHECK, OP_CLOSE, OP_CREATE, OP_OPEN, OP_REFRESH, PAGE, REQ_SIZE,
    ShmDevice, ShmShared,
};

const MEMORY: usize = 64 << 20;
/// Where a request is copied to, and where a page list is built.
const REQ_AT: u64 = 0x100;
const LIST_AT: u64 = 0x4000;
/// The first page the files use; the scratch area is below it.
const FIRST_PAGE: u32 = 0x10000;
const FILE_MAX: u64 = 16 << 20;

const ENOENT: i32 = 2;
const EEXIST: i32 = 17;
const EISDIR: i32 = 21;
const EINVAL: i32 = 22;
const EFBIG: i32 = 27;

enum Cmd {
    Put(String, Vec<u8>, Sender<()>),
    Content(String, Sender<Vec<u8>>),
    Truncate(String, u64, Sender<()>),
    GuestExport(Vec<u8>, bool, Sender<u32>),
    GuestRelease(u32, Sender<()>),
}

pub(crate) struct FakeKwshm {
    tx: Sender<Cmd>,
    stop: Arc<AtomicBool>,
    mute: Arc<AtomicBool>,
    delay_ms: Arc<AtomicU64>,
    seen: Arc<Mutex<Vec<(u32, u32)>>>,
    thread: Option<JoinHandle<()>>,
}

impl FakeKwshm {
    pub(crate) fn start(shared: Arc<ShmShared>) -> FakeKwshm {
        let (tx, rx) = mpsc::channel();
        let stop = Arc::new(AtomicBool::new(false));
        let mute = Arc::new(AtomicBool::new(false));
        let delay_ms = Arc::new(AtomicU64::new(0));
        let seen = Arc::new(Mutex::new(Vec::new()));
        let mut k = Kernel {
            dev: ShmDevice::new(Some(shared.clone()), true),
            mem: vec![0; MEMORY],
            files: HashMap::new(),
            by_id: HashMap::new(),
            next_id: 1,
            next_page: FIRST_PAGE,
            allocated: 0,
            taken: Vec::new(),
        };
        let (s, m, d, sn) = (stop.clone(), mute.clone(), delay_ms.clone(), seen.clone());
        let thread = thread::spawn(move || k.run(&shared, &rx, &s, &m, &d, &sn));
        FakeKwshm {
            tx,
            stop,
            mute,
            delay_ms,
            seen,
            thread: Some(thread),
        }
    }

    fn ask<T>(&self, make: impl FnOnce(Sender<T>) -> Cmd) -> T {
        let (tx, rx) = mpsc::channel();
        self.tx.send(make(tx)).expect("the fake kernel is running");
        rx.recv_timeout(Duration::from_secs(10))
            .expect("the fake kernel answered")
    }

    /// A /dev/shm file.
    pub(crate) fn put(&self, name: &str, content: &[u8]) {
        self.ask(|t| Cmd::Put(name.into(), content.to_vec(), t));
    }

    pub(crate) fn content(&self, name: &str) -> Vec<u8> {
        self.ask(|t| Cmd::Content(name.into(), t))
    }

    /// The next CHECK of `name` answers 1; a REFRESH takes the new size.
    pub(crate) fn truncate(&self, name: &str, size: u64) {
        self.ask(|t| Cmd::Truncate(name.into(), size, t));
    }

    /// A guest export's id.
    pub(crate) fn guest_export(&self, content: &[u8], writable: bool) -> u32 {
        self.ask(|t| Cmd::GuestExport(content.to_vec(), writable, t))
    }

    pub(crate) fn guest_release(&self, id: u32) {
        self.ask(|t| Cmd::GuestRelease(id, t));
    }

    /// The requests it took, in order: the op and the id.
    pub(crate) fn seen(&self) -> Vec<(u32, u32)> {
        self.seen.lock().unwrap().clone()
    }

    /// Takes no request while on.
    pub(crate) fn mute(&self, on: bool) {
        self.mute.store(on, SeqCst);
    }

    /// Answers each request this long after it took it.
    pub(crate) fn delay(&self, d: Duration) {
        self.delay_ms.store(d.as_millis() as u64, SeqCst);
    }
}

impl Drop for FakeKwshm {
    fn drop(&mut self) {
        self.stop.store(true, SeqCst);
        if let Some(t) = self.thread.take() {
            let _ = t.join();
        }
    }
}

struct File {
    pages: Vec<u32>,
    size: u64,
    id: Option<u32>,
    generation: u32,
    stale: bool,
}

struct Kernel {
    dev: ShmDevice,
    mem: Vec<u8>,
    files: HashMap<String, File>,
    by_id: HashMap<u32, String>,
    next_id: u32,
    next_page: u32,
    allocated: u32,
    /// Requests taken and not yet answered, with the time to answer them.
    taken: Vec<(Instant, [u8; REQ_SIZE])>,
}

impl Kernel {
    fn run(
        &mut self,
        shared: &ShmShared,
        rx: &Receiver<Cmd>,
        stop: &AtomicBool,
        mute: &AtomicBool,
        delay_ms: &AtomicU64,
        seen: &Mutex<Vec<(u32, u32)>>,
    ) {
        while !stop.load(SeqCst) {
            shared.control().wait_idle(Some(Duration::from_millis(2)));
            while let Ok(cmd) = rx.try_recv() {
                self.command(cmd);
            }
            self.dev.serve(&mut GuestMem::new(&mut self.mem));
            while !mute.load(SeqCst) {
                let n =
                    self.dev
                        .request(&mut GuestMem::new(&mut self.mem), REQ_AT, REQ_SIZE as i32);
                if n == 0 {
                    break;
                }
                let at = REQ_AT as usize;
                let mut req = [0u8; REQ_SIZE];
                req.copy_from_slice(&self.mem[at..at + REQ_SIZE]);
                let (op, id) = (u32_at(&req, 0), u32_at(&req, 8));
                seen.lock().unwrap().push((op, id));
                let due = Instant::now() + Duration::from_millis(delay_ms.load(SeqCst));
                self.taken.push((due, req));
            }
            let now = Instant::now();
            let (due, later): (Vec<_>, Vec<_>) = self.taken.drain(..).partition(|(t, _)| *t <= now);
            self.taken = later;
            for (_, req) in due {
                self.answer(&req);
            }
        }
    }

    fn command(&mut self, cmd: Cmd) {
        match cmd {
            Cmd::Put(name, content, done) => {
                let file = self.make_file(&content);
                self.files.insert(name, file);
                let _ = done.send(());
            }
            Cmd::Content(name, tx) => {
                let f = &self.files[&name];
                let _ = tx.send(self.read_file(f));
            }
            Cmd::Truncate(name, size, done) => {
                if let Some(f) = self.files.get_mut(&name) {
                    f.size = size;
                    f.stale = true;
                }
                let _ = done.send(());
            }
            Cmd::GuestExport(content, writable, tx) => {
                let file = self.make_file(&content);
                let id = self.next_id();
                let flags = FLAG_GUEST | if writable { FLAG_WRITABLE } else { 0 };
                self.attach(id, flags, 1, &file);
                self.files.insert(
                    format!("guest-{id}"),
                    File {
                        id: Some(id),
                        ..file
                    },
                );
                self.by_id.insert(id, format!("guest-{id}"));
                let _ = tx.send(id);
            }
            Cmd::GuestRelease(id, done) => {
                self.dev.detach(id as i32);
                if let Some(name) = self.by_id.remove(&id) {
                    self.files.remove(&name);
                }
                let _ = done.send(());
            }
        }
    }

    fn next_id(&mut self) -> u32 {
        self.next_id += 1;
        self.next_id - 1
    }

    /// A page of its own; every third page leaves a gap, so a file's pages are not one run.
    fn alloc_page(&mut self) -> u32 {
        let p = self.next_page;
        self.next_page += PAGE as u32;
        self.allocated += 1;
        if self.allocated.is_multiple_of(3) {
            self.next_page += PAGE as u32;
        }
        assert!(
            (self.next_page as usize) < MEMORY,
            "the fake kernel's memory is full"
        );
        p
    }

    fn make_file(&mut self, content: &[u8]) -> File {
        let pages: Vec<u32> = (0..content.len().div_ceil(PAGE))
            .map(|_| self.alloc_page())
            .collect();
        for (i, p) in pages.iter().enumerate() {
            let chunk = &content[i * PAGE..content.len().min((i + 1) * PAGE)];
            self.mem[*p as usize..*p as usize + chunk.len()].copy_from_slice(chunk);
        }
        File {
            pages,
            size: content.len() as u64,
            id: None,
            generation: 1,
            stale: false,
        }
    }

    fn read_file(&self, f: &File) -> Vec<u8> {
        let mut out = Vec::new();
        for p in &f.pages {
            out.extend_from_slice(&self.mem[*p as usize..*p as usize + PAGE]);
        }
        out.truncate(f.size as usize);
        out
    }

    /// Builds the page list and calls the import.
    fn attach(&mut self, id: u32, flags: u32, generation: u32, f: &File) {
        let list = LIST_AT as usize;
        for (i, p) in f.pages.iter().enumerate() {
            self.mem[list + 4 * i..list + 4 * i + 4].copy_from_slice(&p.to_le_bytes());
        }
        let m = GuestMem::new(&mut self.mem);
        self.dev.attach(
            &m,
            id as i32,
            flags as i32,
            generation as i32,
            f.size as i64,
            LIST_AT as i64,
            f.pages.len() as i32,
        );
    }

    fn answer(&mut self, req: &[u8; REQ_SIZE]) {
        let (op, tag, id) = (u32_at(req, 0), u32_at(req, 4), u32_at(req, 8));
        let size = u64::from_le_bytes(req[16..24].try_into().unwrap());
        let name = &req[24..];
        let name = &name[..name.iter().position(|&b| b == 0).unwrap_or(name.len())];
        let name = String::from_utf8_lossy(name).into_owned();
        let result = match op {
            OP_OPEN | OP_CREATE => self.open_or_create(op, &name, size),
            OP_REFRESH => self.refresh(id),
            OP_CHECK => match self.by_id.get(&id).and_then(|n| self.files.get(n)) {
                Some(f) => i32::from(f.stale),
                None => -ENOENT,
            },
            OP_CLOSE => match self.by_id.remove(&id) {
                Some(name) => {
                    self.dev.detach(id as i32);
                    if let Some(f) = self.files.get_mut(&name) {
                        f.id = None;
                    }
                    0
                }
                None => -ENOENT,
            },
            _ => -EINVAL,
        };
        self.dev.reply(tag as i32, result);
    }

    fn open_or_create(&mut self, op: u32, name: &str, size: u64) -> i32 {
        if name.is_empty() || name.contains('/') || name.contains("..") {
            return -EINVAL;
        }
        if name == "dir" {
            return -EISDIR;
        }
        let exists = self.files.contains_key(name);
        if op == OP_CREATE {
            if exists {
                return -EEXIST;
            }
            if size > FILE_MAX {
                return -EFBIG;
            }
            let file = self.make_file(&vec![0; size as usize]);
            self.files.insert(name.to_string(), file);
        } else if !exists {
            return -ENOENT;
        }
        let existing = self.files[name].id;
        if let Some(id) = existing {
            return id as i32;
        }
        let id = self.next_id();
        let file = self.files.remove(name).unwrap();
        self.attach(id, FLAG_WRITABLE, file.generation, &file);
        self.files.insert(
            name.to_string(),
            File {
                id: Some(id),
                ..file
            },
        );
        self.by_id.insert(id, name.to_string());
        id as i32
    }

    fn refresh(&mut self, id: u32) -> i32 {
        let Some(name) = self.by_id.get(&id).cloned() else {
            return -ENOENT;
        };
        let mut file = self.files.remove(&name).unwrap();
        file.generation += 1;
        file.stale = false;
        file.pages.truncate((file.size as usize).div_ceil(PAGE));
        let flags = if name.starts_with("guest-") {
            FLAG_GUEST | FLAG_WRITABLE
        } else {
            FLAG_WRITABLE
        };
        self.attach(id, flags, file.generation, &file);
        self.files.insert(name, file);
        0
    }
}

fn u32_at(b: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(b[at..at + 4].try_into().unwrap())
}
