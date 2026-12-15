// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! A 9P2000.L test client (`P9Client`, the guest's kernel) and a server on a test clock
//! (`P9Rig`) whose jobs run at once or wait for the test.

use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};
use std::sync::{Arc, Mutex};
use std::time::Duration;

use crate::fs::{Fs, FsAttr, FsDirEntry, FsError, FsFile, FsOpenFlags};
use crate::limits::ChannelLimits;
use crate::p9::{
    Assembler, ExportId, ExportOpts, ExportSave, HDR, Job, NOFID, NOTAG, Note, P9_PORT, P9Server,
    Qid, R_LERROR, R_READ, Release, StatCounters, T_ATTACH, T_CLUNK, T_FLUSH, T_FSYNC, T_GETATTR,
    T_LCREATE, T_LINK, T_LOPEN, T_MKDIR, T_READ, T_READDIR, T_READLINK, T_REMOVE, T_RENAMEAT,
    T_SETATTR, T_STATFS, T_SYMLINK, T_UNLINKAT, T_VERSION, T_WALK, T_WRITE, VERSION,
};
use crate::vsockhost::{
    MAX_PAYLOAD, OP_CREDIT_REQUEST, OP_CREDIT_UPDATE, OP_SHUTDOWN, SHUT_RCV, SHUT_SEND,
};
use crate::vsocktest::{GuestSock, Pkt, Wire, kept_log};

/// Builds a T message body; `frame` adds the header.
pub(crate) struct Enc(Vec<u8>);

impl Enc {
    pub(crate) fn new() -> Enc {
        Enc(Vec::new())
    }

    pub(crate) fn u8(mut self, v: u8) -> Enc {
        self.0.push(v);
        self
    }

    pub(crate) fn u16(mut self, v: u16) -> Enc {
        self.0.extend_from_slice(&v.to_le_bytes());
        self
    }

    pub(crate) fn u32(mut self, v: u32) -> Enc {
        self.0.extend_from_slice(&v.to_le_bytes());
        self
    }

    pub(crate) fn u64(mut self, v: u64) -> Enc {
        self.0.extend_from_slice(&v.to_le_bytes());
        self
    }

    pub(crate) fn str(self, s: &str) -> Enc {
        self.name(s.as_bytes())
    }

    /// A 9p string of any bytes.
    pub(crate) fn name(self, b: &[u8]) -> Enc {
        self.u16(b.len() as u16).bytes(b)
    }

    pub(crate) fn bytes(mut self, b: &[u8]) -> Enc {
        self.0.extend_from_slice(b);
        self
    }

    pub(crate) fn frame(self, kind: u8, tag: u16) -> Vec<u8> {
        let mut out = ((HDR + self.0.len()) as u32).to_le_bytes().to_vec();
        out.push(kind);
        out.extend_from_slice(&tag.to_le_bytes());
        out.extend_from_slice(&self.0);
        out
    }
}

/// Reads an R frame: its header, then fields in order.
pub(crate) struct Dec<'a> {
    frame: &'a [u8],
    at: usize,
}

impl<'a> Dec<'a> {
    pub(crate) fn new(frame: &'a [u8]) -> Dec<'a> {
        assert!(frame.len() >= HDR, "a frame under 7 bytes");
        assert_eq!(
            u32::from_le_bytes(frame[..4].try_into().unwrap()) as usize,
            frame.len(),
            "size field"
        );
        Dec { frame, at: HDR }
    }

    pub(crate) fn kind(&self) -> u8 {
        self.frame[4]
    }

    pub(crate) fn tag(&self) -> u16 {
        u16::from_le_bytes([self.frame[5], self.frame[6]])
    }

    pub(crate) fn take(&mut self, n: usize) -> &'a [u8] {
        let out = &self.frame[self.at..self.at + n];
        self.at += n;
        out
    }

    pub(crate) fn u8(&mut self) -> u8 {
        self.take(1)[0]
    }

    pub(crate) fn u16(&mut self) -> u16 {
        u16::from_le_bytes(self.take(2).try_into().unwrap())
    }

    pub(crate) fn u32(&mut self) -> u32 {
        u32::from_le_bytes(self.take(4).try_into().unwrap())
    }

    pub(crate) fn u64(&mut self) -> u64 {
        u64::from_le_bytes(self.take(8).try_into().unwrap())
    }

    pub(crate) fn str(&mut self) -> String {
        let n = usize::from(self.u16());
        String::from_utf8(self.take(n).to_vec()).unwrap()
    }

    pub(crate) fn qid(&mut self) -> Qid {
        Qid {
            kind: self.u8(),
            version: self.u32(),
            path: self.u64(),
        }
    }

    pub(crate) fn rest(&self) -> usize {
        self.frame.len() - self.at
    }
}

/// Node's default export options: 30 s per request, no caps.
pub(crate) fn opts() -> ExportOpts {
    ExportOpts {
        read_only: false,
        timeout: Duration::from_secs(30),
        fids: usize::MAX,
        open_files: usize::MAX,
        fid_bytes: usize::MAX,
    }
}

/// The data of an Rread frame.
pub(crate) fn rread(frame: &[u8]) -> Vec<u8> {
    let mut d = Dec::new(frame);
    assert_eq!(d.kind(), R_READ, "an Rread");
    let n = d.u32() as usize;
    d.take(n).to_vec()
}

/// A backend that ignores case, as far as the server can tell: every path is lowercased (Node's case).
pub(crate) struct Lower(pub Arc<dyn Fs>);

impl Fs for Lower {
    fn getattr(&self, path: &str) -> Result<FsAttr, FsError> {
        self.0.getattr(&path.to_lowercase())
    }

    fn readdir(&self, path: &str) -> Result<Vec<FsDirEntry>, FsError> {
        self.0.readdir(&path.to_lowercase())
    }

    fn open(&self, path: &str, flags: FsOpenFlags) -> Result<Box<dyn FsFile>, FsError> {
        self.0.open(&path.to_lowercase(), flags)
    }

    fn mkdir(&self, path: &str, mode: u32) -> Result<(), FsError> {
        self.0.mkdir(&path.to_lowercase(), mode)
    }

    fn symlink(&self, path: &str, target: &str) -> Result<(), FsError> {
        self.0.symlink(&path.to_lowercase(), target)
    }

    fn remove(&self, path: &str, dir: bool) -> Result<(), FsError> {
        self.0.remove(&path.to_lowercase(), dir)
    }

    fn rename(&self, from: &str, to: &str) -> Result<(), FsError> {
        self.0.rename(&from.to_lowercase(), &to.to_lowercase())
    }
}

/// Where a test client's packets go: a server on a rig.
pub(crate) trait P9Net {
    /// A guest packet into the host; the server then runs until it is quiet.
    fn guest_packet(&mut self, pkt: &[u8]);
    /// What the host sent to guest port `port` since the last call.
    fn host_packets(&mut self, port: u32) -> Vec<Pkt>;
}

/// How a rig runs the server's jobs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum RunMode {
    /// At once, on the test thread.
    Inline,
    /// Kept in `held` until the test runs them.
    Held,
}

/// A `P9Server` on a `Wire`, its notes kept and its jobs run as `mode` says.
pub(crate) struct P9Rig {
    pub w: Wire,
    pub srv: P9Server,
    pub held: Vec<(ExportId, Job)>,
    pub released: Vec<Release>,
    pub logs: Arc<Mutex<Vec<String>>>,
    pub mode: RunMode,
    pub connected: Vec<(ExportId, bool)>,
    pub stats: BTreeMap<ExportId, Arc<StatCounters>>,
    /// The host's packets by guest port, until a client takes them.
    inbox: HashMap<u32, Vec<Pkt>>,
    next_port: u32,
}

impl P9Rig {
    pub(crate) fn new(mode: RunMode) -> P9Rig {
        let (log, logs) = kept_log();
        P9Rig {
            w: Wire::new(ChannelLimits::closed()),
            srv: P9Server::new(log),
            held: Vec::new(),
            released: Vec::new(),
            logs,
            mode,
            connected: Vec::new(),
            stats: BTreeMap::new(),
            inbox: HashMap::new(),
            next_port: 1000,
        }
    }

    pub(crate) fn add(&mut self, fs: Arc<dyn Fs>, opts: ExportOpts) -> (ExportId, String) {
        let stats = Arc::new(StatCounters::default());
        let (id, name) = self
            .srv
            .add(&mut self.w.host, fs, opts, stats.clone())
            .expect("an export");
        self.stats.insert(id, stats);
        self.settle();
        (id, name)
    }

    /// `add`, and a client attached to it as uid 0 (its root is fid 0).
    pub(crate) fn mount(&mut self, fs: Arc<dyn Fs>, opts: ExportOpts) -> (ExportId, P9Client) {
        let (id, name) = self.add(fs, opts);
        let mut c = self.client();
        c.attach(self, &name, 0).expect("attach");
        (id, c)
    }

    /// A guest connection to 564, accepted, with Tversion done.
    pub(crate) fn client(&mut self) -> P9Client {
        self.try_client().expect("a connection to 564")
    }

    /// As `client`; None when the host refuses the connection.
    pub(crate) fn try_client(&mut self) -> Option<P9Client> {
        let mut g = GuestSock::new(self.next_port, P9_PORT);
        self.next_port += 1;
        self.guest_packet(&g.request());
        for p in self.host_packets(g.local) {
            g.take(&p);
        }
        if !g.established {
            return None;
        }
        let mut c = P9Client::new(g);
        c.version(self, 1 << 20).expect("Tversion");
        Some(c)
    }

    /// Hands events to the server and runs (Inline) or keeps (Held) its jobs until it is quiet;
    /// its notes are kept and the host's packets wait for their clients.
    pub(crate) fn settle(&mut self) {
        loop {
            let mut moved = false;
            for ev in self.w.host.take_events() {
                moved = true;
                self.srv.on_event(&ev, &mut self.w.host, self.w.now);
            }
            for (e, job) in self.srv.take_jobs() {
                moved = true;
                match self.mode {
                    RunMode::Inline => {
                        let d = job.run();
                        self.srv.done(d, &mut self.w.host, self.w.now);
                    }
                    RunMode::Held => self.held.push((e, job)),
                }
            }
            for n in self.srv.take_notes() {
                moved = true;
                match n {
                    Note::Connected(e, up) => self.connected.push((e, up)),
                    Note::Release(r) => self.released.push(r),
                }
            }
            for p in self.w.sent() {
                moved = true;
                self.inbox.entry(p.h.dst_port).or_default().push(p);
            }
            if !moved {
                break;
            }
        }
    }

    /// Runs held job `i` and settles.
    pub(crate) fn run(&mut self, i: usize) {
        let (_, job) = self.held.remove(i);
        let d = job.run();
        self.srv.done(d, &mut self.w.host, self.w.now);
        self.settle();
    }

    /// The clock moves on by `d`: the host's timers, then the server's.
    pub(crate) fn advance(&mut self, d: Duration) {
        self.w.now += d;
        self.w.host.on_timer(self.w.now);
        self.srv.on_timer(&mut self.w.host, self.w.now);
        self.settle();
    }

    pub(crate) fn remove(&mut self, id: ExportId) {
        self.srv.remove(id, &mut self.w.host, self.w.now);
        self.settle();
    }

    pub(crate) fn shutdown(&mut self) {
        self.srv.shutdown(&mut self.w.host);
        self.settle();
    }

    /// The session of `id` as a snapshot keeps it, read back from Node's JSON as a file holds it.
    pub(crate) fn save(&self, id: ExportId) -> Result<ExportSave, String> {
        let s = self.srv.save_export(id, &self.w.host)?;
        ExportSave::from_json(&s.to_json())
    }

    /// A new host side that takes over `saved` on `fs`, as a restore does: the connection
    /// adopted, the export served again; its reopen job ran (Inline) or waits (Held).
    pub(crate) fn restored(
        mode: RunMode,
        fs: Arc<dyn Fs>,
        opts: ExportOpts,
        saved: &ExportSave,
    ) -> (P9Rig, ExportId) {
        let mut r = P9Rig::new(mode);
        let conn = r.w.host.adopt(&saved.conn).expect("the connection adopted");
        let stats = Arc::new(StatCounters::default());
        let now = r.w.now;
        let (id, name) = r
            .srv
            .restore_export(&mut r.w.host, fs, opts, stats.clone(), saved, conn, now)
            .expect("the export restored");
        assert_eq!(name, saved.name, "the saved name");
        r.stats.insert(id, stats);
        r.settle();
        (r, id)
    }
}

impl P9Net for P9Rig {
    fn guest_packet(&mut self, pkt: &[u8]) {
        self.w.host.input(pkt, self.w.now);
        self.settle();
    }

    fn host_packets(&mut self, port: u32) -> Vec<Pkt> {
        self.inbox.remove(&port).unwrap_or_default()
    }
}

/// Rgetattr's fields.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Attr {
    pub qid: Qid,
    pub mode: u32,
    pub uid: u32,
    pub gid: u32,
    pub nlink: u64,
    pub size: u64,
    pub blksize: u64,
    pub blocks: u64,
    pub atime: (u64, u64),
    pub mtime: (u64, u64),
    pub ctime: (u64, u64),
}

/// One Rreaddir entry.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct DirEnt {
    pub qid: Qid,
    pub offset: u64,
    pub kind: u8,
    pub name: String,
}

/// Rstatfs's fields.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct StatFs {
    pub kind: u32,
    pub bsize: u32,
    pub blocks: u64,
    pub bfree: u64,
    pub bavail: u64,
    pub files: u64,
    pub ffree: u64,
    pub namelen: u32,
}

/// Tsetattr's fields.
#[derive(Clone, Debug, Default, PartialEq)]
pub(crate) struct SetAttr {
    pub valid: u32,
    pub mode: u32,
    pub uid: u32,
    pub gid: u32,
    pub size: u64,
    pub atime: (u64, u64),
    pub mtime: (u64, u64),
}

/// A reply's frame, or the errno of an Rlerror.
fn answer(frame: Vec<u8>) -> Result<Vec<u8>, u32> {
    if frame[4] == R_LERROR {
        return Err(Dec::new(&frame).u32());
    }
    Ok(frame)
}

/// One guest connection to the server, as the guest's kernel uses it: each call answers
/// `Result<T, errno>`.
pub(crate) struct P9Client {
    pub g: GuestSock,
    asm: Assembler,
    /// Bytes waiting for the host's credit.
    out: VecDeque<u8>,
    next_tag: u16,
    next_fid: u32,
    /// Tags sent and not answered (a flushed one is forgotten).
    waiting: BTreeSet<u16>,
    got: VecDeque<(u16, Vec<u8>)>,
    /// Replies to tags nobody waits for.
    pub stray: Vec<u16>,
    /// False: the guest leaves what the host sent unread, so the host's credit runs out.
    pub reading: bool,
    /// Every reply frame, when kept.
    pub frames: Option<Vec<Vec<u8>>>,
}

impl P9Client {
    pub(crate) fn new(g: GuestSock) -> P9Client {
        P9Client {
            g,
            asm: Assembler::new(1 << 24),
            out: VecDeque::new(),
            next_tag: 1,
            next_fid: 1,
            waiting: BTreeSet::new(),
            got: VecDeque::new(),
            stray: Vec::new(),
            reading: true,
            frames: None,
        }
    }

    /// Takes what the host sent, reads the replies in it, and sends what credit allows.
    pub(crate) fn sync(&mut self, net: &mut impl P9Net) {
        loop {
            let pkts = net.host_packets(self.g.local);
            let asked = pkts.iter().any(|p| p.h.op == OP_CREDIT_REQUEST);
            for p in &pkts {
                self.g.take(p);
            }
            let n = if self.reading { self.g.rx.len() } else { 0 };
            if n > 0 {
                let b = self.g.app_read(n);
                self.asm.push(&b);
                while let Some(f) = self.asm.next() {
                    let f = f.expect("a reply frame");
                    if let Some(all) = &mut self.frames {
                        all.push(f.clone());
                    }
                    let tag = u16::from_le_bytes([f[5], f[6]]);
                    if self.waiting.remove(&tag) {
                        self.got.push_back((tag, f));
                    } else {
                        self.stray.push(tag);
                    }
                }
            }
            let mut sent = false;
            while self.g.established && !self.out.is_empty() {
                let k = (self.g.credit() as usize)
                    .min(self.out.len())
                    .min(MAX_PAYLOAD);
                if k == 0 {
                    break;
                }
                let bytes: Vec<u8> = self.out.drain(..k).collect();
                let pkt = self.g.data(&bytes);
                net.guest_packet(&pkt);
                sent = true;
            }
            if !sent && self.g.established && (n > 0 || asked) {
                // The host learns the guest's fwd_cnt, so its credit comes back.
                net.guest_packet(&self.g.pkt(OP_CREDIT_UPDATE, 0, &[]));
                sent = true;
            }
            if !sent && pkts.is_empty() {
                return;
            }
        }
    }

    /// Sends a request without waiting; a Tflush forgets the tag it names.
    pub(crate) fn send(&mut self, net: &mut impl P9Net, kind: u8, body: Enc, tag: u16) {
        let frame = body.frame(kind, tag);
        if kind == T_FLUSH && frame.len() >= HDR + 2 {
            self.waiting
                .remove(&u16::from_le_bytes([frame[HDR], frame[HDR + 1]]));
        }
        self.waiting.insert(tag);
        self.out.extend(frame);
        self.sync(net);
    }

    /// Sends bytes as they are (any frames, or parts of one); their replies count as stray.
    pub(crate) fn send_raw(&mut self, net: &mut impl P9Net, bytes: &[u8]) {
        self.out.extend(bytes);
        self.sync(net);
    }

    /// The replies that came, in order.
    pub(crate) fn replies(&mut self, net: &mut impl P9Net) -> Vec<(u16, Result<Vec<u8>, u32>)> {
        self.sync(net);
        self.got.drain(..).map(|(t, f)| (t, answer(f))).collect()
    }

    /// Sends a request and takes its reply (it must come at once); `tag` None picks one.
    pub(crate) fn rpc(
        &mut self,
        net: &mut impl P9Net,
        kind: u8,
        body: Enc,
        tag: Option<u16>,
    ) -> Result<Vec<u8>, u32> {
        let tag = tag.unwrap_or_else(|| self.tag());
        self.send(net, kind, body, tag);
        let at = self.got.iter().position(|(t, _)| *t == tag);
        let at = at.unwrap_or_else(|| panic!("no reply to tag {tag} (type {kind})"));
        let (_, f) = self.got.remove(at).expect("the reply");
        let f = answer(f)?;
        assert_eq!(f[4], kind + 1, "the reply's type");
        Ok(f)
    }

    /// The guest closes its end.
    pub(crate) fn end(&mut self, net: &mut impl P9Net) {
        net.guest_packet(&self.g.pkt(OP_SHUTDOWN, SHUT_RCV | SHUT_SEND, &[]));
        self.sync(net);
    }

    fn tag(&mut self) -> u16 {
        let t = self.next_tag;
        self.next_tag = self.next_tag % 0xfff0 + 1;
        t
    }

    fn fid(&mut self) -> u32 {
        let f = self.next_fid;
        self.next_fid += 1;
        f
    }

    pub(crate) fn version(
        &mut self,
        net: &mut impl P9Net,
        msize: u32,
    ) -> Result<(u32, String), u32> {
        let f = self.rpc(
            net,
            T_VERSION,
            Enc::new().u32(msize).str(VERSION),
            Some(NOTAG),
        )?;
        let mut d = Dec::new(&f);
        Ok((d.u32(), d.str()))
    }

    /// Tattach as `uid`: on fid 0 for uid 0, else on a new fid.
    pub(crate) fn attach(
        &mut self,
        net: &mut impl P9Net,
        name: &str,
        uid: u32,
    ) -> Result<Qid, u32> {
        let fid = if uid == 0 { 0 } else { self.fid() };
        let body = Enc::new()
            .u32(fid)
            .u32(NOFID)
            .str("root")
            .str(name)
            .u32(uid);
        Ok(Dec::new(&self.rpc(net, T_ATTACH, body, None)?).qid())
    }

    /// Twalk from `fid` to `newfid`: the qids walked.
    pub(crate) fn walk_to<N: AsRef<[u8]>>(
        &mut self,
        net: &mut impl P9Net,
        fid: u32,
        newfid: u32,
        names: &[N],
    ) -> Result<Vec<Qid>, u32> {
        let mut e = Enc::new().u32(fid).u32(newfid).u16(names.len() as u16);
        for n in names {
            e = e.name(n.as_ref());
        }
        let f = self.rpc(net, T_WALK, e, None)?;
        let mut d = Dec::new(&f);
        let n = d.u16();
        Ok((0..n).map(|_| d.qid()).collect())
    }

    /// Twalk to a new fid: the qids, and the fid when the walk went all the way.
    pub(crate) fn walk<N: AsRef<[u8]>>(
        &mut self,
        net: &mut impl P9Net,
        fid: u32,
        names: &[N],
    ) -> Result<(Vec<Qid>, Option<u32>), u32> {
        let newfid = self.fid();
        let qids = self.walk_to(net, fid, newfid, names)?;
        let whole = qids.len() == names.len();
        Ok((qids, whole.then_some(newfid)))
    }

    /// A walk from the root (fid 0) to `path`, then Tlopen: the new fid.
    pub(crate) fn open(
        &mut self,
        net: &mut impl P9Net,
        path: &str,
        flags: u32,
    ) -> Result<u32, u32> {
        let names: Vec<&str> = path.split('/').filter(|s| !s.is_empty()).collect();
        let fid = self.fid();
        self.walk_to(net, 0, fid, &names)?;
        self.lopen(net, fid, flags)?;
        Ok(fid)
    }

    pub(crate) fn lopen(&mut self, net: &mut impl P9Net, fid: u32, flags: u32) -> Result<Qid, u32> {
        let f = self.rpc(net, T_LOPEN, Enc::new().u32(fid).u32(flags), None)?;
        Ok(Dec::new(&f).qid())
    }

    pub(crate) fn read(
        &mut self,
        net: &mut impl P9Net,
        fid: u32,
        offset: u64,
        count: u32,
    ) -> Result<Vec<u8>, u32> {
        let body = Enc::new().u32(fid).u64(offset).u32(count);
        Ok(rread(&self.rpc(net, T_READ, body, None)?))
    }

    pub(crate) fn write(
        &mut self,
        net: &mut impl P9Net,
        fid: u32,
        offset: u64,
        data: &[u8],
    ) -> Result<u32, u32> {
        let body = Enc::new()
            .u32(fid)
            .u64(offset)
            .u32(data.len() as u32)
            .bytes(data);
        Ok(Dec::new(&self.rpc(net, T_WRITE, body, None)?).u32())
    }

    pub(crate) fn getattr(&mut self, net: &mut impl P9Net, fid: u32) -> Result<Attr, u32> {
        let f = self.rpc(net, T_GETATTR, Enc::new().u32(fid).u64(0x7ff), None)?;
        let mut d = Dec::new(&f);
        d.u64();
        let qid = d.qid();
        let (mode, uid, gid, nlink) = (d.u32(), d.u32(), d.u32(), d.u64());
        d.u64();
        let (size, blksize, blocks) = (d.u64(), d.u64(), d.u64());
        let atime = (d.u64(), d.u64());
        let mtime = (d.u64(), d.u64());
        let ctime = (d.u64(), d.u64());
        Ok(Attr {
            qid,
            mode,
            uid,
            gid,
            nlink,
            size,
            blksize,
            blocks,
            atime,
            mtime,
            ctime,
        })
    }

    pub(crate) fn setattr(
        &mut self,
        net: &mut impl P9Net,
        fid: u32,
        s: &SetAttr,
    ) -> Result<(), u32> {
        let body = Enc::new()
            .u32(fid)
            .u32(s.valid)
            .u32(s.mode)
            .u32(s.uid)
            .u32(s.gid)
            .u64(s.size)
            .u64(s.atime.0)
            .u64(s.atime.1)
            .u64(s.mtime.0)
            .u64(s.mtime.1);
        self.rpc(net, T_SETATTR, body, None).map(drop)
    }

    pub(crate) fn truncate(
        &mut self,
        net: &mut impl P9Net,
        fid: u32,
        size: u64,
    ) -> Result<(), u32> {
        let s = SetAttr {
            valid: 8,
            size,
            ..SetAttr::default()
        };
        self.setattr(net, fid, &s)
    }

    pub(crate) fn readdir(
        &mut self,
        net: &mut impl P9Net,
        fid: u32,
        offset: u64,
        count: u32,
    ) -> Result<Vec<DirEnt>, u32> {
        let body = Enc::new().u32(fid).u64(offset).u32(count);
        let f = self.rpc(net, T_READDIR, body, None)?;
        let mut d = Dec::new(&f);
        assert_eq!(d.u32() as usize, d.rest(), "Rreaddir's count");
        let mut out = Vec::new();
        while d.rest() > 0 {
            let qid = d.qid();
            let (offset, kind, name) = (d.u64(), d.u8(), d.str());
            out.push(DirEnt {
                qid,
                offset,
                kind,
                name,
            });
        }
        Ok(out)
    }

    /// Every name, read in pieces of `count` bytes.
    pub(crate) fn readdir_all(
        &mut self,
        net: &mut impl P9Net,
        fid: u32,
        count: u32,
    ) -> Result<Vec<String>, u32> {
        let mut all = Vec::new();
        let mut offset = 0;
        loop {
            let part = self.readdir(net, fid, offset, count)?;
            let Some(last) = part.last() else {
                return Ok(all);
            };
            offset = last.offset;
            all.extend(part.into_iter().map(|e| e.name));
        }
    }

    /// Tlcreate of `name` in the directory `fid` (mode 0o644): the fid is the open file after.
    pub(crate) fn lcreate<N: AsRef<[u8]>>(
        &mut self,
        net: &mut impl P9Net,
        fid: u32,
        name: N,
        flags: u32,
    ) -> Result<Qid, u32> {
        let body = Enc::new()
            .u32(fid)
            .name(name.as_ref())
            .u32(flags)
            .u32(0o644)
            .u32(0);
        Ok(Dec::new(&self.rpc(net, T_LCREATE, body, None)?).qid())
    }

    pub(crate) fn mkdir(
        &mut self,
        net: &mut impl P9Net,
        dfid: u32,
        name: &str,
    ) -> Result<Qid, u32> {
        let body = Enc::new().u32(dfid).str(name).u32(0o755).u32(0);
        Ok(Dec::new(&self.rpc(net, T_MKDIR, body, None)?).qid())
    }

    pub(crate) fn symlink(
        &mut self,
        net: &mut impl P9Net,
        dfid: u32,
        name: &str,
        target: &str,
    ) -> Result<Qid, u32> {
        let body = Enc::new().u32(dfid).str(name).str(target).u32(0);
        Ok(Dec::new(&self.rpc(net, T_SYMLINK, body, None)?).qid())
    }

    pub(crate) fn readlink(&mut self, net: &mut impl P9Net, fid: u32) -> Result<String, u32> {
        Ok(Dec::new(&self.rpc(net, T_READLINK, Enc::new().u32(fid), None)?).str())
    }

    pub(crate) fn unlinkat(
        &mut self,
        net: &mut impl P9Net,
        dfid: u32,
        name: &str,
        flags: u32,
    ) -> Result<(), u32> {
        let body = Enc::new().u32(dfid).str(name).u32(flags);
        self.rpc(net, T_UNLINKAT, body, None).map(drop)
    }

    pub(crate) fn renameat(
        &mut self,
        net: &mut impl P9Net,
        od: u32,
        on: &str,
        nd: u32,
        nn: &str,
    ) -> Result<(), u32> {
        let body = Enc::new().u32(od).str(on).u32(nd).str(nn);
        self.rpc(net, T_RENAMEAT, body, None).map(drop)
    }

    /// Tlink: a new name in the directory `dfid` for the file `fid`.
    pub(crate) fn link(
        &mut self,
        net: &mut impl P9Net,
        dfid: u32,
        fid: u32,
        name: &str,
    ) -> Result<(), u32> {
        let body = Enc::new().u32(dfid).u32(fid).str(name);
        self.rpc(net, T_LINK, body, None).map(drop)
    }

    pub(crate) fn remove(&mut self, net: &mut impl P9Net, fid: u32) -> Result<(), u32> {
        self.rpc(net, T_REMOVE, Enc::new().u32(fid), None).map(drop)
    }

    pub(crate) fn clunk(&mut self, net: &mut impl P9Net, fid: u32) -> Result<(), u32> {
        self.rpc(net, T_CLUNK, Enc::new().u32(fid), None).map(drop)
    }

    pub(crate) fn fsync(&mut self, net: &mut impl P9Net, fid: u32) -> Result<(), u32> {
        self.rpc(net, T_FSYNC, Enc::new().u32(fid).u32(0), None)
            .map(drop)
    }

    pub(crate) fn statfs(&mut self, net: &mut impl P9Net, fid: u32) -> Result<StatFs, u32> {
        let f = self.rpc(net, T_STATFS, Enc::new().u32(fid), None)?;
        let mut d = Dec::new(&f);
        Ok(StatFs {
            kind: d.u32(),
            bsize: d.u32(),
            blocks: d.u64(),
            bfree: d.u64(),
            bavail: d.u64(),
            files: d.u64(),
            ffree: d.u64(),
            namelen: {
                d.u64();
                d.u32()
            },
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::p9::{R_VERSION, T_VERSION, Writer};

    #[test]
    fn enc_and_dec_round_trip_a_frame() {
        let q = Qid {
            kind: 0x80,
            version: 7,
            path: 9,
        };
        let mut w = Writer::new();
        w.u32(8192).str("9P2000.L").qid(&q);
        let f = w.finish(R_VERSION, 5);
        let mut d = Dec::new(&f);
        assert_eq!(
            (d.kind(), d.tag(), d.u32(), d.str(), d.qid(), d.rest()),
            (R_VERSION, 5, 8192, "9P2000.L".into(), q, 0)
        );
        let t = Enc::new()
            .u32(8192)
            .str("9P2000.L")
            .frame(T_VERSION, 0xffff);
        assert_eq!(&t[..7], &[21, 0, 0, 0, T_VERSION, 0xff, 0xff]);
    }
}
