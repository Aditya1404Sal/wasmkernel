// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

use std::collections::VecDeque;

use super::*;

/// The retransmit timeout starts here and doubles on each retry, up to `RTO_MAX`.
const RTO_MIN: Duration = Duration::from_secs(1);
const RTO_MAX: Duration = Duration::from_secs(8);
/// Retransmits without an ACK before the connection is reset.
const MAX_RETRIES: u32 = 8;
/// A connect the backend has not answered this long after the SYN is reset.
const CONNECT_TIMEOUT: Duration = Duration::from_secs(30);
/// The MSS of our SYN-ACK; the guest's segments may be larger (TSO).
const MSS: u16 = 1460;
/// Our window scale, sent when the guest offered scaling.
const WSCALE: u8 = 4;
/// The largest shift the guest may ask for (RFC 7323).
const MAX_WSCALE: u8 = 14;
/// The guest's MSS without the option.
const DEFAULT_MSS: u16 = 536;
/// The guest's MSS is kept at least Linux's `tcp_min_snd_mss` and at most what one packet holds.
const MIN_MSS: usize = 48;
const MAX_SEGMENT: usize = 65535 - 40;
/// Ethernet, IPv4 and TCP headers without options.
const TCP_HEADERS: usize = 54;
const NO_DATA: (&[u8], &[u8]) = (&[], &[]);

const FIN: u8 = 1;
const SYN: u8 = 2;
const RST: u8 = 4;
const PSH: u8 = 8;
pub(super) const ACK: u8 = 16;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum TcpState {
    /// The backend is connecting; the guest has no SYN-ACK yet.
    Connecting,
    SynRcvd,
    Established,
    /// Gone: `put_conn` drops it.
    Closed,
}

/// A TCP header from the guest; `hl` is its length with the options.
struct Segment {
    sport: u16,
    dport: u16,
    seq: u32,
    ack: u32,
    flags: u8,
    win: u16,
    hl: usize,
    mss: Option<u16>,
    wscale: Option<u8>,
}

impl Segment {
    /// None when the header or an option runs past the segment.
    fn parse(t: &[u8]) -> Option<Segment> {
        if t.len() < 20 {
            return None;
        }
        let hl = usize::from(t[12] >> 4) * 4;
        if hl < 20 || hl > t.len() {
            return None;
        }
        let mut s = Segment {
            sport: be16(t, 0),
            dport: be16(t, 2),
            seq: be32(t, 4),
            ack: be32(t, 8),
            flags: t[13],
            win: be16(t, 14),
            hl,
            mss: None,
            wscale: None,
        };
        // 0 ends the options, 1 is one byte, any other is max(2, its length) bytes.
        let mut i = 20;
        while i < hl && t[i] != 0 {
            if t[i] == 1 {
                i += 1;
                continue;
            }
            let n = usize::from(*t[..hl].get(i + 1)?).max(2);
            if i + n > hl {
                return None;
            }
            match (t[i], n) {
                (2, 4..) => s.mss = Some(be16(t, i + 2)),
                (3, 3..) => s.wscale = Some(t[i + 2].min(MAX_WSCALE)),
                _ => {}
            }
            i += n;
        }
        Some(s)
    }
}

/// The fields of a segment to the guest.
#[derive(Clone, Copy)]
struct Head {
    /// The remote, as the guest sees it.
    from: SocketAddrV4,
    gport: u16,
    seq: u32,
    /// Sent only with ACK.
    ack: u32,
    flags: u8,
    wnd: u16,
}

/// A guest connection, terminated here (net.ts's TcpConn).
pub(super) struct Conn {
    id: ConnId,
    /// The remote, as the guest sees it.
    remote: SocketAddrV4,
    gport: u16,
    irs: u32,
    rcv_nxt: u32,
    iss: u32,
    snd_una: u32,
    snd_nxt: u32,
    /// The highest sequence sent: a go-back rewinds `snd_nxt` only, so ACKs of first copies count.
    snd_max: u32,
    /// Our largest segment: the guest's MSS.
    mss: usize,
    snd_wscale: u8,
    rcv_wscale: u8,
    /// The right edge of the guest's window.
    snd_wl: u32,
    /// From `snd_una`: in flight, then unsent.
    pub(super) sendq: VecDeque<u8>,
    state: TcpState,
    /// The backend ended: a FIN after the data.
    remote_eof: bool,
    /// The FIN is before `snd_nxt`.
    fin_sent: bool,
    fin_acked: bool,
    guest_fin: bool,
    paused: bool,
    /// A `Data` came while paused: the one read the pause contract allows.
    late_data: bool,
    rto: Duration,
    retries: u32,
    /// The connect deadline while connecting, then the retransmit timer.
    pub(super) timer: Option<Instant>,
    /// The last window queued for the guest, in bytes.
    last_wnd: usize,
    /// An ACK did not fit in the receive queue: `on_room` sends it.
    pub(super) ack_owed: bool,
}

impl Conn {
    fn new(id: ConnId, remote: SocketAddrV4, s: &Segment, iss: u32) -> Conn {
        Conn {
            id,
            remote,
            gport: s.sport,
            irs: s.seq,
            rcv_nxt: s.seq.wrapping_add(1),
            iss,
            snd_una: iss,
            snd_nxt: iss,
            snd_max: iss,
            mss: usize::from(s.mss.unwrap_or(DEFAULT_MSS)).clamp(MIN_MSS, MAX_SEGMENT),
            snd_wscale: s.wscale.unwrap_or(0),
            rcv_wscale: if s.wscale.is_some() { WSCALE } else { 0 },
            snd_wl: iss.wrapping_add(1).wrapping_add(u32::from(s.win)),
            sendq: VecDeque::new(),
            state: TcpState::Connecting,
            remote_eof: false,
            fin_sent: false,
            fin_acked: false,
            guest_fin: false,
            paused: false,
            late_data: false,
            rto: RTO_MIN,
            retries: 0,
            timer: None,
            last_wnd: 0,
            ack_owed: false,
        }
    }

    fn key(&self) -> (u16, Ipv4Addr, u16) {
        (self.gport, *self.remote.ip(), self.remote.port())
    }

    /// From `snd_una` to `snd_nxt`, the SYN and FIN included.
    fn in_flight(&self) -> usize {
        self.snd_nxt.wrapping_sub(self.snd_una) as usize
    }

    fn advance(&mut self, n: u32) {
        self.snd_nxt = self.snd_nxt.wrapping_add(n);
        if seq_lt(self.snd_max, self.snd_nxt) {
            self.snd_max = self.snd_nxt;
        }
    }

    fn arm(&mut self, now: Instant) {
        if self.timer.is_none() {
            self.timer = Some(now + self.rto);
        }
    }

    /// A header with the window left by the backend's `buffered` bytes.
    fn head(&self, flags: u8, seq: u32, buffered: usize) -> Head {
        let wnd = (RCVBUF.saturating_sub(buffered) >> self.rcv_wscale).min(0xffff) as u16;
        Head {
            from: self.remote,
            gport: self.gport,
            seq,
            ack: self.rcv_nxt,
            flags,
            wnd,
        }
    }

    /// The length of the first frame the timer sends: a go-back-N resend or a probe.
    fn timer_frame(&self) -> Option<usize> {
        if self.state != TcpState::Established {
            return None;
        }
        if self.snd_nxt != self.snd_una {
            let room = seq_diff(self.snd_wl, self.snd_una).max(0) as usize;
            return Some(TCP_HEADERS + self.sendq.len().min(room).min(self.mss));
        }
        (!self.sendq.is_empty()).then_some(TCP_HEADERS)
    }
}

impl NetStack {
    // --- TCP ----------------------------------------------------------------------

    /// A segment from the guest to `dst` (net.ts:1166-1204).
    pub(super) fn tcp_input(
        &mut self,
        t: &[u8],
        dst: Ipv4Addr,
        now: Instant,
        out: &mut dyn Output,
        be: &mut dyn Backend,
    ) {
        let Some(s) = Segment::parse(t) else {
            self.stats.malformed += 1;
            return;
        };
        let payload = &t[s.hl..];
        let found = self.conn_keys.get(&(s.sport, dst, s.dport)).copied();
        if s.flags & (SYN | ACK) == SYN {
            if let Some(id) = found {
                if self.conns.get(&id).is_some_and(|c| c.irs == s.seq) {
                    return self.conn_input(id, &s, payload, now, out, be);
                }
                if let Some(mut old) = self.take_conn(id) {
                    self.end_conn(&mut old, be, true);
                }
            }
            return self.tcp_open(&s, dst, now, out, be);
        }
        if let Some(id) = found {
            return self.conn_input(id, &s, payload, now, out, be);
        }
        if s.flags & RST != 0 {
            return;
        }
        // No such connection: a reset.
        let mut h = Head {
            from: SocketAddrV4::new(dst, s.dport),
            gport: s.sport,
            seq: s.ack,
            ack: 0,
            flags: RST,
            wnd: 0,
        };
        if s.flags & ACK == 0 {
            let n = payload.len() as u32 + u32::from(s.flags & FIN);
            (h.seq, h.ack, h.flags) = (0, s.seq.wrapping_add(n), RST | ACK);
        }
        self.push_tcp(out, h, &[], NO_DATA);
    }

    /// A SYN for a new connection: the policy's checks, then the backend's connect; the SYN-ACK
    /// waits for its answer.
    fn tcp_open(
        &mut self,
        s: &Segment,
        dst: Ipv4Addr,
        now: Instant,
        out: &mut dyn Output,
        be: &mut dyn Backend,
    ) {
        let remote = SocketAddrV4::new(dst, s.dport);
        let reset = Head {
            from: remote,
            gport: s.sport,
            seq: 0,
            ack: s.seq.wrapping_add(1),
            flags: RST | ACK,
            wnd: 0,
        };
        let Some(host) = self.backend_host(dst) else {
            self.push_tcp(out, reset, &[], NO_DATA);
            return;
        };
        if !be.is_name_address(host) && !self.policy.allows(host, s.dport, Kind::Tcp) {
            if self.refusals.first(Kind::Tcp, dst, s.dport) {
                self.log(&format!(
                    "[net] tcp connect {remote}: denied by the network policy"
                ));
            }
            self.push_tcp(out, reset, &[], NO_DATA);
            return;
        }
        if let Some(max) = self.policy.max_tcp
            && self.conns.len() >= max
        {
            if !self.tcp_cap_logged {
                self.tcp_cap_logged = true;
                self.log(&format!(
                    "[net] tcp: the network policy allows {max} connections at most"
                ));
            }
            self.push_tcp(out, reset, &[], NO_DATA);
            return;
        }
        self.last_conn += 1;
        let id = ConnId(self.last_conn);
        let iss = (splitmix64(self.seed.wrapping_add(self.last_conn)) >> 32) as u32;
        let mut c = Conn::new(id, remote, s, iss);
        c.timer = Some(now + CONNECT_TIMEOUT);
        self.conn_keys.insert(c.key(), id);
        self.put_conn(c);
        self.stats.tcp_opened += 1;
        be.connect(id, SocketAddrV4::new(host, s.dport));
    }

    /// Takes a connection out to work on it; `put_conn` puts it back with its timer.
    pub(super) fn take_conn(&mut self, id: ConnId) -> Option<Conn> {
        let c = self.conns.remove(&id)?;
        if let Some(at) = c.timer {
            self.timers.remove(&(at, id));
        }
        Some(c)
    }

    pub(super) fn put_conn(&mut self, c: Conn) {
        if c.state == TcpState::Closed {
            return;
        }
        if let Some(at) = c.timer {
            self.timers.insert((at, c.id));
        }
        self.conns.insert(c.id, c);
    }

    /// Closes `c`; the backend's side too unless the backend closed it itself.
    fn end_conn(&mut self, c: &mut Conn, be: &mut dyn Backend, destroy: bool) {
        c.state = TcpState::Closed;
        c.timer = None;
        if self.conn_keys.get(&c.key()) == Some(&c.id) {
            self.conn_keys.remove(&c.key());
        }
        if destroy {
            be.destroy(c.id);
        }
    }

    fn conn_input(
        &mut self,
        id: ConnId,
        s: &Segment,
        payload: &[u8],
        now: Instant,
        out: &mut dyn Output,
        be: &mut dyn Backend,
    ) {
        let Some(mut c) = self.take_conn(id) else {
            return;
        };
        self.segment(&mut c, s, payload, now, out, be);
        self.put_conn(c);
    }

    /// A guest segment for `c` (net.ts:512-568).
    fn segment(
        &mut self,
        c: &mut Conn,
        s: &Segment,
        payload: &[u8],
        now: Instant,
        out: &mut dyn Output,
        be: &mut dyn Backend,
    ) {
        if s.flags & RST != 0 {
            return self.end_conn(c, be, true);
        }
        if s.flags & SYN != 0 {
            // A retransmitted SYN: answered again once there is something to say.
            if c.state == TcpState::SynRcvd {
                c.snd_nxt = c.iss;
                c.timer = None;
                self.syn_ack(c, now, out, be);
            }
            return;
        }
        if s.flags & ACK == 0 || c.state == TcpState::Connecting {
            return;
        }
        if seq_lt(c.snd_una, s.ack) && seq_le(s.ack, c.snd_max) {
            let mut n = s.ack.wrapping_sub(c.snd_una) as usize;
            if c.state == TcpState::SynRcvd {
                c.state = TcpState::Established;
                n -= 1;
            }
            // One past the data is the FIN.
            c.fin_acked |= n > c.sendq.len();
            c.sendq.drain(..n.min(c.sendq.len()));
            if c.sendq.is_empty() && c.sendq.capacity() > KEEP_CAPACITY {
                c.sendq = VecDeque::new();
            }
            c.snd_una = s.ack;
            // The guest has first copies a go-back had not sent again yet.
            if seq_lt(c.snd_nxt, s.ack) {
                c.snd_nxt = s.ack;
                c.fin_sent = c.fin_acked;
            }
            c.retries = 0;
            c.rto = RTO_MIN;
            c.timer = None;
            if c.snd_una != c.snd_nxt {
                c.arm(now);
            }
        }
        if c.state == TcpState::SynRcvd {
            return;
        }
        if seq_le(c.snd_una, s.ack) {
            c.snd_wl = s.ack.wrapping_add(u32::from(s.win) << c.snd_wscale);
        }
        if c.snd_una == c.snd_nxt {
            c.retries = 0; // a window probe answered
        }
        let fin = s.flags & FIN != 0;
        // A zero-length segment before rcv_nxt (a window probe, a keepalive) is answered too.
        let need_ack = !payload.is_empty() || fin || seq_lt(s.seq, c.rcv_nxt);
        if need_ack {
            // In order only: a segment past rcv_nxt, or wholly before it, gets a duplicate ACK.
            let skip = seq_diff(c.rcv_nxt, s.seq);
            if skip >= 0 && (skip as usize) < payload.len() + usize::from(fin) {
                take_data(c, &payload[skip as usize..], fin, be);
            }
        }
        let before = c.snd_nxt;
        self.flush(c, now, out, be);
        if need_ack && c.snd_nxt == before {
            self.tcp_control(c, ACK, out, be);
        }
        if c.guest_fin && c.fin_acked {
            self.end_conn(c, be, true);
        }
    }

    /// A backend event for a connection (net.ts:452-498).
    pub(super) fn conn_event(
        &mut self,
        ev: Event,
        now: Instant,
        out: &mut dyn Output,
        be: &mut dyn Backend,
    ) {
        let id = match &ev {
            Event::Connected(id)
            | Event::Data(id, _)
            | Event::End(id)
            | Event::Drained(id)
            | Event::Closed(id, _) => *id,
            _ => return,
        };
        let Some(mut conn) = self.take_conn(id) else {
            return;
        };
        let c = &mut conn;
        match ev {
            Event::Connected(_) if c.state == TcpState::Connecting => {
                c.state = TcpState::SynRcvd;
                c.timer = None;
                self.syn_ack(c, now, out, be);
            }
            Event::Data(..) if c.paused && c.late_data => {
                self.log(&format!(
                    "[net] tcp {}: the backend ignored pause, resetting",
                    c.remote
                ));
                self.tcp_control(c, RST | ACK, out, be);
                self.end_conn(c, be, true);
            }
            // Data after the end would follow the FIN: dropped.
            Event::Data(_, d) if !c.remote_eof => {
                c.late_data = c.paused;
                c.sendq.extend(&d);
                if !c.paused && c.sendq.len() >= SNDBUF_HIGH {
                    c.paused = true;
                    be.pause(id);
                }
                self.flush(c, now, out, be);
            }
            Event::End(_) => {
                c.remote_eof = true;
                self.flush(c, now, out, be);
            }
            Event::Drained(_) if c.state == TcpState::Established && c.last_wnd < RCVBUF / 2 => {
                self.tcp_control(c, ACK, out, be);
            }
            Event::Closed(_, err) if c.state == TcpState::Connecting => {
                if let Some(e) = err {
                    self.log(&format!("[net] tcp connect {}: {}", c.remote, e.text));
                }
                self.refuse(c, out);
                self.end_conn(c, be, false);
            }
            Event::Closed(_, Some(e)) => {
                self.log(&format!("[net] tcp {}: {}", c.remote, e.text));
                self.tcp_control(c, RST | ACK, out, be);
                self.end_conn(c, be, false);
            }
            Event::Closed(_, None) => {
                c.remote_eof = true;
                self.flush(c, now, out, be);
            }
            _ => {}
        }
        self.put_conn(conn);
    }

    /// The connect deadline, or the retransmit timer (net.ts:426-450). A resend or probe that
    /// finds the receive queue full waits one more RTO, not counted as a retry.
    pub(super) fn conn_timer(
        &mut self,
        c: &mut Conn,
        now: Instant,
        out: &mut dyn Output,
        be: &mut dyn Backend,
    ) {
        if c.state == TcpState::Connecting {
            self.log(&format!("[net] tcp connect {}: timed out", c.remote));
            self.refuse(c, out);
            return self.end_conn(c, be, true);
        }
        if let Some(len) = c.timer_frame()
            && !out.fits(len)
        {
            out.want_room();
            c.arm(now);
            return;
        }
        c.retries += 1;
        if c.retries > MAX_RETRIES {
            self.log(&format!(
                "[net] tcp {}: guest unresponsive, resetting",
                c.remote
            ));
            self.tcp_control(c, RST | ACK, out, be);
            return self.end_conn(c, be, true);
        }
        c.rto = (c.rto * 2).min(RTO_MAX);
        if c.state == TcpState::SynRcvd {
            c.snd_nxt = c.iss;
            self.syn_ack(c, now, out, be);
        } else if c.snd_nxt != c.snd_una {
            // Go back N: the link loses nothing, but the guest may drop frames.
            c.snd_nxt = c.snd_una;
            c.fin_sent = false;
            self.flush(c, now, out, be);
        } else if !c.sendq.is_empty() {
            // A zero-window probe: a byte before the window makes the guest ACK.
            let h = c.head(ACK, c.snd_una.wrapping_sub(1), be.buffered(c.id));
            self.conn_push(c, h, &[], (0, 0), out);
            c.arm(now);
        }
    }

    /// Sends what the guest's window allows, then the FIN when due (net.ts:390-414). It stops at
    /// the first frame the receive queue has no room for.
    pub(super) fn flush(
        &mut self,
        c: &mut Conn,
        now: Instant,
        out: &mut dyn Output,
        be: &mut dyn Backend,
    ) {
        if c.state != TcpState::Established {
            return;
        }
        let mut sent = false;
        let mut held = false;
        loop {
            let off = c.in_flight();
            let unsent = c.sendq.len().saturating_sub(off);
            let room = seq_diff(c.snd_wl, c.snd_nxt);
            if unsent == 0 || room <= 0 {
                break;
            }
            let n = unsent.min(room as usize).min(c.mss);
            if !out.fits(TCP_HEADERS + n) {
                held = true;
                break;
            }
            let h = c.head(ACK | PSH, c.snd_nxt, be.buffered(c.id));
            self.conn_push(c, h, &[], (off, n), out);
            c.advance(n as u32);
            sent = true;
        }
        if c.remote_eof && !c.fin_sent && !held && c.in_flight() == c.sendq.len() {
            if out.fits(TCP_HEADERS) {
                self.tcp_control(c, FIN | ACK, out, be);
                c.advance(1);
                c.fin_sent = true;
                sent = true;
            } else {
                held = true;
            }
        }
        if held {
            out.want_room();
        }
        if sent || (!c.sendq.is_empty() && seq_diff(c.snd_wl, c.snd_nxt) <= 0) {
            c.arm(now);
        }
        if c.paused && c.sendq.len() < SNDBUF_HIGH / 2 {
            c.paused = false;
            c.late_data = false;
            be.resume(c.id);
        }
    }

    /// The SYN-ACK: MSS 1460, then our window scale when either side scales.
    fn syn_ack(&mut self, c: &mut Conn, now: Instant, out: &mut dyn Output, be: &dyn Backend) {
        let [m0, m1] = MSS.to_be_bytes();
        let opts = [2, 4, m0, m1, 1, 3, 3, c.rcv_wscale];
        let n = if c.snd_wscale != 0 || c.rcv_wscale != 0 {
            8
        } else {
            4
        };
        let h = c.head(SYN | ACK, c.iss, be.buffered(c.id));
        self.conn_push(c, h, &opts[..n], (0, 0), out);
        c.snd_nxt = c.iss;
        c.advance(1);
        c.arm(now);
    }

    /// The RST|ACK for a SYN whose connect failed (net.ts's refuse).
    fn refuse(&mut self, c: &Conn, out: &mut dyn Output) {
        let h = Head {
            from: c.remote,
            gport: c.gport,
            seq: 0,
            ack: c.rcv_nxt,
            flags: RST | ACK,
            wnd: 0,
        };
        self.push_tcp(out, h, &[], NO_DATA);
    }

    /// A segment without data at `snd_nxt`: an ACK, a FIN or a RST. An ACK that does not fit
    /// is owed until the guest takes frames.
    pub(super) fn tcp_control(
        &mut self,
        c: &mut Conn,
        flags: u8,
        out: &mut dyn Output,
        be: &dyn Backend,
    ) {
        let h = c.head(flags, c.snd_nxt, be.buffered(c.id));
        if !self.conn_push(c, h, &[], (0, 0), out) && flags == ACK {
            c.ack_owed = true;
            out.want_room();
        }
    }

    /// A segment of `c` with `data` = (offset, length) of its send queue. Only a queued frame
    /// tells the guest its window and ACK.
    fn conn_push(
        &mut self,
        c: &mut Conn,
        h: Head,
        opts: &[u8],
        (off, n): (usize, usize),
        out: &mut dyn Output,
    ) -> bool {
        if !self.push_tcp(out, h, opts, queued(&c.sendq, off, n)) {
            return false;
        }
        c.last_wnd = usize::from(h.wnd) << c.rcv_wscale;
        c.ack_owed = false;
        true
    }

    /// A segment to the guest; `data` is its payload in two parts (the halves of a send queue).
    fn push_tcp(
        &mut self,
        out: &mut dyn Output,
        h: Head,
        opts: &[u8],
        data: (&[u8], &[u8]),
    ) -> bool {
        let hl = 20 + opts.len();
        let len = hl + data.0.len() + data.1.len();
        let mac = self.guest_mac;
        let from = *h.from.ip();
        let Some(mut f) = self.ip_frame(from, GUEST, PROTO_TCP, len, mac) else {
            return false;
        };
        put16(&mut f, 34, h.from.port());
        put16(&mut f, 36, h.gport);
        f[38..42].copy_from_slice(&h.seq.to_be_bytes());
        let ack = if h.flags & ACK != 0 { h.ack } else { 0 };
        f[42..46].copy_from_slice(&ack.to_be_bytes());
        f[46] = ((hl / 4) << 4) as u8;
        f[47] = h.flags;
        put16(&mut f, 48, h.wnd);
        f[54..54 + opts.len()].copy_from_slice(opts);
        let d = 34 + hl;
        f[d..d + data.0.len()].copy_from_slice(data.0);
        f[d + data.0.len()..].copy_from_slice(data.1);
        let c = checksum(&f[34..], pseudo(from, GUEST, PROTO_TCP, len));
        put16(&mut f, 50, c);
        out.push(f)
    }
}

/// In-order data and FIN from the guest. Data goes to the backend up to the free buffer; the
/// FIN only after all of it.
fn take_data(c: &mut Conn, data: &[u8], fin: bool, be: &mut dyn Backend) {
    if c.guest_fin {
        return;
    }
    let n = data.len().min(RCVBUF.saturating_sub(be.buffered(c.id)));
    if n > 0 {
        be.write(c.id, &data[..n]);
        c.rcv_nxt = c.rcv_nxt.wrapping_add(n as u32);
    }
    if fin && n == data.len() {
        c.guest_fin = true;
        c.rcv_nxt = c.rcv_nxt.wrapping_add(1);
        be.end(c.id);
    }
}

/// `len` bytes of `q` from `off`, as the two parts of its ring; empty when out of range.
fn queued(q: &VecDeque<u8>, off: usize, len: usize) -> (&[u8], &[u8]) {
    let (a, b) = q.as_slices();
    let Some(end) = off.checked_add(len).filter(|&e| e <= q.len()) else {
        return NO_DATA;
    };
    if off >= a.len() {
        (&b[off - a.len()..end - a.len()], &[])
    } else if end <= a.len() {
        (&a[off..end], &[])
    } else {
        (&a[off..], &b[..end - a.len()])
    }
}

/// `a - b` in sequence space (net.ts:224-227).
fn seq_diff(a: u32, b: u32) -> i32 {
    a.wrapping_sub(b) as i32
}

fn seq_lt(a: u32, b: u32) -> bool {
    seq_diff(a, b) < 0
}

fn seq_le(a: u32, b: u32) -> bool {
    seq_diff(a, b) <= 0
}

/// splitmix64's step: the initial sequence numbers from the seed and the connection count.
fn splitmix64(x: u64) -> u64 {
    let mut z = x.wrapping_add(0x9e37_79b9_7f4a_7c15);
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::netpolicy::Range;
    use crate::netstack::tests::{ip, open};
    use crate::nettest::*;
    use std::net::Ipv4Addr;
    use std::time::Duration;

    // --- TCP ------------------------------------------------------------------------

    const D: Ipv4Addr = Ipv4Addr::new(93, 184, 215, 14);
    const C1: ConnId = ConnId(1);

    /// A SYN from the guest's `port` to D:80.
    fn syn(port: u16, seq: u32, opts: &[u8]) -> Vec<u8> {
        tcp(port, D, 80, seq, 0, SYN, &[], opts)
    }

    /// A segment from guest port 40005 to D:80.
    fn seg(seq: u32, ack: u32, flags: u8, payload: &[u8]) -> Vec<u8> {
        tcp(40005, D, 80, seq, ack, flags, payload, &[])
    }

    /// Opens C1 from guest port 40005 (its ISN 1) to D:80 and ACKs the SYN-ACK with `win`.
    fn established<B: TestBackend>(h: &mut Harness<B>, opts: &[u8], win: u16) -> u32 {
        established_on(h, 40005, C1, opts, win)
    }

    /// Opens `id` from guest `port` (its ISN 1) to D:80 and ACKs the SYN-ACK with `win`.
    fn established_on<B: TestBackend>(
        h: &mut Harness<B>,
        port: u16,
        id: ConnId,
        opts: &[u8],
        win: u16,
    ) -> u32 {
        h.send(&syn(port, 1, opts));
        h.event(Event::Connected(id));
        let r = h.take();
        assert_eq!(r.len(), 1);
        assert_eq!(r[0].flags, Some(SYN | ACK));
        let iss = r[0].seq.unwrap();
        let ack = iss.wrapping_add(1);
        h.send(&tcp_win(port, D, 80, 2, ack, ACK, &[], &[], win));
        assert!(h.take().is_empty());
        iss
    }

    fn refused(text: &str) -> Option<NetError> {
        Some(NetError {
            refused: true,
            text: text.into(),
        })
    }

    #[test]
    fn a_refused_connect_and_an_unknown_segment_are_resets() {
        let mut h = open();
        h.send(&tcp(40000, GATEWAY, 8080, 100, 0, SYN, &[], &[]));
        assert!(h.take().is_empty(), "the SYN-ACK waits for the connect");
        let to = SocketAddrV4::new(Ipv4Addr::LOCALHOST, 8080);
        assert_eq!(h.be.connects, [(C1, to)]);
        h.event(Event::Closed(C1, refused("Connection refused")));
        let r = h.take();
        assert_eq!(r.len(), 1);
        assert_eq!(
            (r[0].flags, r[0].seq, r[0].ack),
            (Some(20), Some(0), Some(101))
        );
        assert_eq!((r[0].src, r[0].sport), (Some(GATEWAY), Some(8080)));
        assert_eq!((r[0].dst, r[0].dport), (Some(GUEST), Some(40000)));
        assert_eq!(
            h.lines(),
            ["[net] tcp connect 10.0.2.2:8080: Connection refused"]
        );
        assert_eq!(h.stack.tcp_count(), 0);
        assert!(h.be.destroyed.is_empty(), "the backend closed it itself");

        h.send(&tcp(40001, GATEWAY, 8080, 5, 77, ACK, &[], &[]));
        let r = h.take();
        assert_eq!(r.len(), 1);
        assert_eq!(
            (r[0].flags, r[0].seq, r[0].ack),
            (Some(4), Some(77), Some(0))
        );
        // Without ACK: RST|ACK for the segment's data and FIN; a RST gets nothing.
        h.send(&tcp(40002, GATEWAY, 8080, 5, 0, FIN, b"abc", &[]));
        h.send(&tcp(40003, GATEWAY, 8080, 5, 9, RST | ACK, &[], &[]));
        let r = h.take();
        assert_eq!(r.len(), 1);
        assert_eq!(
            (r[0].flags, r[0].seq, r[0].ack),
            (Some(20), Some(0), Some(9))
        );
        assert_eq!(h.stack.stats().tcp_opened, 1);
        assert_eq!(h.lines().len(), 1);
    }

    #[test]
    fn tcp_echo_with_handshake_tso_data_and_close() {
        let mut h = Harness::new(EchoBackend::default(), Policy::open());
        let mss_ws = [2, 4, 5, 0xb4, 1, 3, 3, 7];
        h.send(&tcp(40002, GATEWAY, 7, 1000, 0, SYN, &[], &mss_ws));
        let r = h.take();
        assert_eq!(r.len(), 1);
        assert_eq!((r[0].flags, r[0].ack), (Some(18), Some(1001)));
        assert_eq!(r[0].f[46], 7 << 4, "8 option bytes");
        assert_eq!(r[0].f[54..62], [2, 4, 5, 0xb4, 1, 3, 3, 4]);
        assert_eq!(r[0].win, Some(16384));
        let mut snd = 1001u32;
        let mut rcv = r[0].seq.unwrap().wrapping_add(1);
        h.send(&tcp(40002, GATEWAY, 7, snd, rcv, ACK, &[], &[]));

        let data: Vec<u8> = (0..300 * 1024).map(|i| ((i * 7) & 255) as u8).collect();
        for chunk in data.chunks(65000) {
            h.send(&tcp(40002, GATEWAY, 7, snd, rcv, ACK, chunk, &[]));
            snd = snd.wrapping_add(chunk.len() as u32);
        }
        h.send(&tcp(40002, GATEWAY, 7, snd, rcv, FIN | ACK, &[], &[]));
        snd = snd.wrapping_add(1);

        let mut got = Vec::new();
        let mut fin = false;
        for _ in 0..1000 {
            let r = h.take();
            if r.is_empty() {
                break;
            }
            for f in r {
                let flags = f.flags.unwrap();
                assert_eq!(flags & RST, 0, "unexpected RST");
                if !f.payload.is_empty() {
                    assert_eq!(f.seq, Some(rcv), "in-order segment");
                    assert!(f.payload.len() <= 1460);
                    got.extend_from_slice(&f.payload);
                    rcv = rcv.wrapping_add(f.payload.len() as u32);
                }
                if flags & FIN != 0 {
                    fin = true;
                    rcv = rcv.wrapping_add(1);
                }
                h.send(&tcp(40002, GATEWAY, 7, snd, rcv, ACK, &[], &[]));
            }
        }
        assert!(fin, "a FIN");
        assert_eq!(got.len(), data.len());
        assert!(got == data, "the data came back");
        assert_eq!(h.stack.tcp_count(), 0);
    }

    #[test]
    fn retransmits_after_the_rto_and_keeps_to_the_window() {
        let mut h = open();
        let iss = established(&mut h, &[2, 4, 5, 0xb4], 65535);
        let t0 = h.now;
        h.event(Event::Data(C1, vec![1; 100 * 1024]));
        let r = h.take();
        // 65535 bytes of window: 44 full segments and one of 1295.
        assert_eq!(r.iter().map(|f| f.payload.len()).sum::<usize>(), 65535);
        assert_eq!(r.len(), 45);
        assert_eq!(r[0].seq, Some(iss.wrapping_add(1)));
        assert_eq!(h.stack.queued_bytes(), 100 * 1024);
        assert_eq!(h.stack.next_deadline(), Some(t0 + Duration::from_secs(1)));
        h.advance(Duration::from_millis(999));
        assert!(h.take().is_empty());
        h.advance(Duration::from_millis(1));
        let r = h.take();
        assert_eq!(r.len(), 45);
        assert_eq!(
            r[0].seq,
            Some(iss.wrapping_add(1)),
            "go back N from snd_una"
        );
        assert_eq!(h.stack.next_deadline(), Some(t0 + Duration::from_secs(3)));
    }

    #[test]
    fn the_rto_doubles_to_8_s_and_resets_after_8_retries() {
        let mut h = open();
        let iss = established(&mut h, &[2, 4, 5, 0xb4], 65535);
        h.event(Event::Data(C1, vec![7; 100]));
        assert_eq!(h.take().len(), 1);
        let mut resent = Vec::new();
        let mut reset = Vec::new();
        for s in 1..=60 {
            h.advance(Duration::from_secs(1));
            for f in h.take() {
                if f.flags == Some(RST | ACK) {
                    assert_eq!(f.seq, Some(iss.wrapping_add(101)));
                    reset.push(s);
                } else {
                    assert_eq!((f.seq, f.payload.len()), (Some(iss.wrapping_add(1)), 100));
                    resent.push(s);
                }
            }
        }
        assert_eq!(resent, [1, 3, 7, 15, 23, 31, 39, 47]);
        assert_eq!(reset, [55]);
        assert_eq!(
            h.lines(),
            ["[net] tcp 93.184.215.14:80: guest unresponsive, resetting"]
        );
        assert_eq!(h.be.destroyed, [C1]);
        assert_eq!(h.stack.tcp_count(), 0);
        assert_eq!(h.stack.next_deadline(), None);
    }

    #[test]
    fn a_zero_window_gets_probes() {
        let mut h = open();
        let iss = established(&mut h, &[], 0);
        h.event(Event::Data(C1, b"0123456789".to_vec()));
        assert!(h.take().is_empty(), "no room in the window");
        h.advance(Duration::from_secs(1));
        let r = h.take();
        assert_eq!(r.len(), 1);
        assert_eq!((r[0].flags, r[0].seq), (Some(ACK), Some(iss)));
        assert!(r[0].payload.is_empty());
        h.advance(Duration::from_secs(1));
        assert!(h.take().is_empty(), "the RTO doubled");
        h.advance(Duration::from_secs(1));
        assert_eq!(h.take().len(), 1);
        // The window opens: the data goes.
        h.send(&tcp_win(
            40005,
            D,
            80,
            2,
            iss.wrapping_add(1),
            ACK,
            &[],
            &[],
            100,
        ));
        let r = h.take();
        assert_eq!(r.len(), 1);
        assert_eq!(r[0].payload, b"0123456789");
    }

    #[test]
    fn half_close_both_ways() {
        let mut h = open();
        let iss = established(&mut h, &[], 65535);
        let at = |n: u32| iss.wrapping_add(n);
        h.send(&seg(2, at(1), FIN | ACK, &[]));
        assert_eq!(h.be.ended, [C1]);
        let r = h.take();
        assert_eq!(r.len(), 1);
        assert_eq!((r[0].flags, r[0].ack), (Some(ACK), Some(3)));
        h.event(Event::Data(C1, b"x".to_vec()));
        h.event(Event::End(C1));
        let r = h.take();
        assert_eq!(r.len(), 2);
        assert_eq!(
            (r[0].seq, r[0].payload.as_slice()),
            (Some(at(1)), &b"x"[..])
        );
        assert_eq!((r[1].flags, r[1].seq), (Some(FIN | ACK), Some(at(2))));
        assert_eq!(h.stack.tcp_count(), 1);
        h.send(&seg(3, at(3), ACK, &[]));
        assert_eq!(h.stack.tcp_count(), 0);
        assert_eq!(h.be.destroyed, [C1]);
        assert!(h.take().is_empty());

        // The other way round: the host ends first, the guest still sends, then ends.
        h.send(&syn(40006, 1, &[]));
        h.event(Event::Connected(ConnId(2)));
        let iss = h.take()[0].seq.unwrap();
        let at = |n: u32| iss.wrapping_add(n);
        let seg2 = |seq, ack, flags, p: &[u8]| tcp(40006, D, 80, seq, ack, flags, p, &[]);
        h.send(&seg2(2, at(1), ACK, &[]));
        h.event(Event::Closed(ConnId(2), None));
        let r = h.take();
        assert_eq!(
            (r.len(), r[0].flags, r[0].seq),
            (1, Some(FIN | ACK), Some(at(1)))
        );
        h.send(&seg2(2, at(2), ACK, b"late"));
        assert_eq!(h.be.written[&ConnId(2)], b"late");
        assert_eq!(h.take()[0].ack, Some(6));
        h.send(&seg2(6, at(2), FIN | ACK, &[]));
        assert_eq!(h.be.ended, [C1, ConnId(2)]);
        assert_eq!(h.take()[0].ack, Some(7));
        assert_eq!(h.stack.tcp_count(), 0);
    }

    #[test]
    fn a_retransmitted_syn_is_answered_again() {
        let mut h = open();
        h.send(&syn(40005, 1, &[]));
        h.send(&syn(40005, 1, &[]));
        assert!(h.take().is_empty(), "nothing to say while connecting");
        h.event(Event::Connected(C1));
        let first = h.take();
        h.send(&syn(40005, 1, &[]));
        let again = h.take();
        assert_eq!((first.len(), again.len()), (1, 1));
        assert_eq!(again[0].flags, Some(SYN | ACK));
        assert_eq!(again[0].seq, first[0].seq);
        assert_eq!(h.be.connects.len(), 1);
        h.send(&syn(40005, 99, &[]));
        assert_eq!(h.be.destroyed, [C1]);
        assert_eq!(h.be.connects.len(), 2);
        assert_eq!(h.be.connects[1].0, ConnId(2));
        assert_eq!(h.stack.tcp_count(), 1);
        assert!(h.take().is_empty());
        assert_eq!(h.stack.stats().tcp_opened, 2);
    }

    #[test]
    fn the_send_buffer_pauses_and_resumes_the_backend() {
        let mut h = open();
        established(&mut h, &[2, 4, 5, 0xb4], 65535);
        h.event(Event::Data(C1, vec![3; 600 * 1024]));
        assert_eq!(h.be.paused, [C1]);
        for _ in 0..100 {
            let r = h.take();
            let Some(last) = r.last() else { break };
            let hi = last.seq.unwrap().wrapping_add(last.payload.len() as u32);
            h.send(&tcp_win(40005, D, 80, 2, hi, ACK, &[], &[], 65535));
            let q = h.stack.queued_bytes();
            if q < SNDBUF_HIGH / 2 {
                assert_eq!(h.be.resumed, [C1], "{q}");
            } else {
                assert!(h.be.resumed.is_empty(), "{q}");
            }
        }
        assert_eq!(h.stack.queued_bytes(), 0);
        assert_eq!(h.be.resumed, [C1]);
        assert_eq!(h.be.paused, [C1]);
    }

    #[test]
    fn the_window_follows_the_backends_buffer() {
        let mut h = open();
        let iss = established(&mut h, &[2, 4, 5, 0xb4, 1, 3, 3, 0], 65535);
        h.send(&seg(2, iss.wrapping_add(1), ACK, b"a"));
        assert_eq!(h.take()[0].win, Some(16384), "RCVBUF >> 4");
        h.be.buffered.insert(C1, 200 * 1024);
        h.send(&seg(3, iss.wrapping_add(1), ACK, b"b"));
        assert_eq!(h.take()[0].win, Some(3584));
        // The last window was under half of RCVBUF: a drain sends the new one.
        h.be.buffered.insert(C1, 0);
        h.event(Event::Drained(C1));
        let r = h.take();
        assert_eq!((r.len(), r[0].flags, r[0].win), (1, Some(ACK), Some(16384)));
        h.event(Event::Drained(C1));
        assert!(h.take().is_empty());
        h.be.buffered.insert(C1, 300 * 1024);
        h.send(&seg(4, iss.wrapping_add(1), ACK, b"c"));
        let r = h.take();
        assert_eq!(
            (r[0].ack, r[0].win),
            (Some(4), Some(0)),
            "nothing taken past RCVBUF"
        );
        h.be.buffered.insert(C1, 0);
        h.event(Event::Drained(C1));
        assert_eq!(h.take()[0].win, Some(16384));
    }

    #[test]
    fn data_past_the_free_buffer_is_not_taken() {
        let mut h = open();
        let iss = established(&mut h, &[2, 4, 5, 0xb4, 1, 3, 3, 7], 65535);
        h.be.buffered.insert(C1, 250 * 1024);
        let mut snd = 2u32;
        for c in vec![5u8; 64 * 1024].chunks(16 * 1024) {
            h.send(&seg(snd, iss.wrapping_add(1), ACK, c));
            snd += c.len() as u32;
        }
        assert_eq!(h.be.written[&C1].len(), 6 * 1024);
        let r = h.take();
        assert_eq!(r.len(), 4);
        assert!(r.iter().all(|f| f.ack == Some(2 + 6144)), "{r:?}");
        // A FIN behind data that was not taken waits too.
        h.send(&seg(2 + 6144, iss.wrapping_add(1), FIN | ACK, &[1; 7000]));
        assert!(h.be.ended.is_empty());
        assert_eq!(h.take()[0].ack, Some(2 + 12288));
    }

    #[test]
    fn out_of_order_data_gets_a_duplicate_ack() {
        let mut h = open();
        let iss = established(&mut h, &[], 65535);
        let una = iss.wrapping_add(1);
        h.send(&seg(2, una, ACK, b"abc"));
        assert_eq!(h.take()[0].ack, Some(5));
        h.send(&seg(105, una, ACK, b"zzz"));
        let r = h.take();
        assert_eq!(r.len(), 1);
        assert_eq!((r[0].flags, r[0].ack), (Some(ACK), Some(5)));
        h.send(&seg(2, una, ACK, b"abc"));
        h.send(&seg(3, una, ACK, b"bc"));
        let r = h.take();
        assert_eq!(r.len(), 2);
        assert!(r.iter().all(|f| f.flags == Some(ACK) && f.ack == Some(5)));
        assert_eq!(h.be.written[&C1], b"abc");
        assert!(h.be.ended.is_empty());
        // Partly old: trimmed to the new part.
        h.send(&seg(3, una, ACK, b"bcde"));
        assert_eq!(h.be.written[&C1], b"abcde");
        assert_eq!(h.take()[0].ack, Some(7));
    }

    #[test]
    fn an_old_segment_that_acks_new_data_releases_the_rest() {
        let mut h = open();
        let iss = established(&mut h, &[2, 4, 5, 0xb4], 1460);
        let abc = |ack: u32| tcp_win(40005, D, 80, 2, ack, ACK, b"abc", &[], 1460);
        h.send(&abc(iss.wrapping_add(1)));
        h.take();
        h.event(Event::Data(C1, vec![9; 3000]));
        let r = h.take();
        assert_eq!((r.len(), r[0].payload.len()), (1, 1460));
        // A resent "abc" carries the ACK of those 1460 bytes: the next segment goes at once.
        h.send(&abc(iss.wrapping_add(1461)));
        let r = h.take();
        assert_eq!(r.len(), 1);
        assert_eq!(
            (r[0].seq, r[0].ack),
            (Some(iss.wrapping_add(1461)), Some(5))
        );
        assert_eq!(r[0].payload.len(), 1460);
        assert_eq!(h.be.written[&C1], b"abc");
    }

    #[test]
    fn tcp_follows_the_policy() {
        let mut p = Policy::open();
        p.deny = vec![Range::parse("8.8.8.0/24").unwrap()];
        let mut h = Harness::new(FakeBackend::default(), p);
        let g = ip(8, 8, 8, 8);
        h.send(&tcp(40000, g, 443, 10, 0, SYN, &[], &[]));
        h.send(&tcp(40001, g, 443, 20, 0, SYN, &[], &[]));
        let r = h.take();
        assert_eq!(r.len(), 2);
        assert!(r.iter().all(|f| f.flags == Some(RST | ACK)));
        assert_eq!((r[0].ack, r[1].ack), (Some(11), Some(21)));
        assert!(h.be.connects.is_empty());
        assert_eq!(
            h.lines(),
            ["[net] tcp connect 8.8.8.8:443: denied by the network policy"]
        );
        assert_eq!(h.stack.stats().tcp_opened, 0);

        let mut p = Policy::open();
        p.max_tcp = Some(2);
        let mut h = Harness::new(FakeBackend::default(), p);
        for port in 40000..40004 {
            h.send(&syn(port, 1, &[]));
        }
        assert_eq!(h.be.connects.len(), 2);
        let r = h.take();
        assert_eq!(r.len(), 2);
        assert!(r.iter().all(|f| f.flags == Some(RST | ACK)));
        assert_eq!(
            h.lines(),
            ["[net] tcp: the network policy allows 2 connections at most"]
        );
        assert_eq!(h.stack.tcp_count(), 2);

        let mut p = Policy::open();
        p.deny = vec![Range::parse("127.0.0.0/8").unwrap()];
        let mut h = Harness::new(FakeBackend::default(), p);
        h.send(&tcp(40000, GATEWAY, 80, 1, 0, SYN, &[], &[]));
        h.send(&tcp(40001, DNS, 53, 1, 0, SYN, &[], &[]));
        let r = h.take();
        assert_eq!(r.len(), 2);
        assert!(r.iter().all(|f| f.flags == Some(RST | ACK)));
        assert!(h.be.connects.is_empty());
        assert_eq!(
            h.lines(),
            ["[net] tcp connect 10.0.2.2:80: denied by the network policy"]
        );

        let be = FakeBackend {
            names: vec![ip(198, 18, 0, 1)],
            ..FakeBackend::default()
        };
        let mut h = Harness::new(be, Policy::closed());
        h.send(&tcp(40000, ip(198, 18, 0, 1), 80, 1, 0, SYN, &[], &[]));
        let to = SocketAddrV4::new(ip(198, 18, 0, 1), 80);
        assert_eq!(h.be.connects, [(C1, to)]);
        assert!(h.take().is_empty());
    }

    #[test]
    fn a_full_receive_queue_holds_tcp_and_drops_the_rest() {
        let be = FakeBackend {
            udp: true,
            ..FakeBackend::default()
        };
        let mut h = Harness::new(be, Policy::open());
        h.out.cap = 16384;
        h.send(&udp(5000, ip(1, 1, 1, 1), 53, b"q"));
        let iss = established(&mut h, &[2, 4, 5, 0xb4, 1, 3, 3, 7], 65535);
        let data: Vec<u8> = (0..1 << 20).map(|i| (i % 251) as u8).collect();
        h.event(Event::Data(C1, data.clone()));
        assert!(h.out.bytes() <= 16384);
        assert!(h.out.wants_room);
        let held = h.out.frames().len();
        for _ in 0..30 {
            h.advance(Duration::from_secs(1));
            assert!(h.out.bytes() <= 16384);
        }
        assert_eq!(
            h.out.frames().len(),
            held,
            "nothing resent into a full queue"
        );
        assert!(h.lines().is_empty());
        let queued: Vec<Parsed> = h.out.frames().iter().map(|f| parse(f)).collect();
        assert!(queued.iter().all(|f| f.flags.unwrap() & RST == 0));
        let seqs: std::collections::BTreeSet<u32> = queued.iter().map(|f| f.seq.unwrap()).collect();
        assert_eq!(seqs.len(), queued.len(), "no two copies of a segment");
        assert_eq!(h.out.dropped, 0);
        h.event(Event::Datagram(FlowId(1), vec![0; 1400]));
        assert_eq!(h.out.dropped, 1);

        let mut got = Vec::new();
        let mut rcv = iss.wrapping_add(1);
        for _ in 0..10_000 {
            if got.len() == data.len() {
                break;
            }
            for f in h.take() {
                assert_eq!(f.flags.unwrap() & RST, 0, "no reset");
                if !f.payload.is_empty() {
                    assert_eq!(f.seq, Some(rcv), "in order");
                    got.extend_from_slice(&f.payload);
                    rcv = rcv.wrapping_add(f.payload.len() as u32);
                }
            }
            h.send(&seg(2, rcv, ACK, &[]));
            h.room();
            assert!(h.out.bytes() <= 16384);
        }
        assert_eq!(got.len(), data.len());
        assert!(got == data);
        assert_eq!(h.stack.tcp_count(), 1);
        assert!(h.lines().is_empty());
    }

    #[test]
    fn bad_tcp_segments_are_dropped_and_counted() {
        let mut h = open();
        let mut off4 = syn(40000, 1, &[]);
        off4[14 + 20 + 12] = 4 << 4;
        let mut past = syn(40000, 1, &[]);
        past[14 + 20 + 12] = 15 << 4;
        let frames = [
            ipv4(6, GUEST, D, &[0; 19]),
            off4,
            past,
            syn(40000, 1, &[2, 8, 5, 0xb4]),
            syn(40000, 1, &[1, 1, 1, 2]),
            syn(40000, 1, &[3, 3, 7, 3]),
        ];
        for f in &frames {
            h.send(f);
        }
        assert!(h.take().is_empty());
        assert!(h.be.connects.is_empty());
        assert_eq!(h.stack.stats().malformed, 6);
        // 0 ends the options; 1 is one byte; a short MSS option is read as no MSS.
        h.send(&syn(40000, 1, &[1, 0, 9, 9]));
        h.send(&syn(40001, 1, &[2, 2, 1, 1]));
        assert_eq!(h.be.connects.len(), 2);
        assert_eq!(h.stack.stats().malformed, 6);
    }

    #[test]
    fn the_guests_mss_bounds_segments_and_sequence_numbers_wrap() {
        let mut h = open();
        let isn = u32::MAX - 1;
        h.send(&syn(40005, isn, &[]));
        h.event(Event::Connected(C1));
        let r = h.take();
        assert_eq!(r[0].ack, Some(u32::MAX));
        assert_eq!(
            r[0].f[46],
            6 << 4,
            "the MSS only: no window scale offered, none sent"
        );
        let una = r[0].seq.unwrap().wrapping_add(1);
        h.send(&seg(u32::MAX, una, ACK, &[]));
        h.send(&seg(u32::MAX, una, ACK, b"0123456789"));
        assert_eq!(h.be.written[&C1], b"0123456789");
        assert_eq!(h.take()[0].ack, Some(9));
        h.event(Event::Data(C1, vec![1; 2000]));
        let r = h.take();
        let sizes: Vec<usize> = r.iter().map(|f| f.payload.len()).collect();
        assert_eq!(sizes, [536, 536, 536, 392], "536 without the option");

        // A guest MSS past what one packet holds is cut to it.
        h.send(&syn(40006, 1, &[2, 4, 0xff, 0xff, 1, 3, 3, 14]));
        h.event(Event::Connected(ConnId(2)));
        let iss = h.take()[0].seq.unwrap();
        h.send(&tcp(40006, D, 80, 2, iss.wrapping_add(1), ACK, &[], &[]));
        h.event(Event::Data(ConnId(2), vec![2; 70000]));
        let r = h.take();
        assert_eq!(r[0].payload.len(), 65535 - 40);
        assert_eq!(r[0].f.len(), 14 + 65535);
    }

    #[test]
    fn backend_closes_and_stack_close() {
        let mut h = open();
        let iss = established(&mut h, &[], 65535);
        h.event(Event::Closed(
            C1,
            Some(NetError {
                refused: false,
                text: "Connection reset by peer".into(),
            }),
        ));
        let r = h.take();
        assert_eq!(r.len(), 1);
        assert_eq!(
            (r[0].flags, r[0].seq),
            (Some(RST | ACK), Some(iss.wrapping_add(1)))
        );
        assert_eq!(
            h.lines(),
            ["[net] tcp 93.184.215.14:80: Connection reset by peer"]
        );
        assert_eq!(h.stack.tcp_count(), 0);
        // Events for a closed connection find nothing.
        h.event(Event::Data(C1, b"x".to_vec()));
        h.event(Event::Connected(C1));
        assert!(h.take().is_empty());

        // A guest RST closes its connection; close() closes the rest without a RST.
        h.send(&syn(40006, 1, &[]));
        h.send(&syn(40007, 1, &[]));
        h.send(&syn(40008, 1, &[]));
        h.event(Event::Connected(ConnId(2)));
        h.take();
        h.send(&tcp(40006, D, 80, 2, 0, RST, &[], &[]));
        assert_eq!(h.be.destroyed, [ConnId(2)]);
        h.event(Event::Connected(ConnId(3)));
        h.take();
        assert!(h.stack.next_deadline().is_some());
        h.stack.close(&mut h.be);
        assert_eq!(h.be.destroyed, [ConnId(2), ConnId(3), ConnId(4)]);
        assert_eq!(h.stack.tcp_count(), 0);
        assert_eq!(h.stack.next_deadline(), None);
        assert!(h.take().is_empty());
    }

    #[test]
    fn a_window_update_dropped_at_the_cap_is_owed_until_room() {
        let mut h = open();
        h.out.cap = 3 * 1514;
        let ws = [2, 4, 5, 0xb4, 1, 3, 3, 7];
        let iss = established(&mut h, &ws, 65535);
        let iss2 = established_on(&mut h, 40006, ConnId(2), &ws, 65535);
        // C1 uploads into a full backend: window 0.
        h.be.buffered.insert(C1, RCVBUF);
        h.send(&seg(2, iss.wrapping_add(1), ACK, b"x"));
        assert_eq!(h.take()[0].win, Some(0));
        // C2 downloads and fills the queue; the guest takes no frames.
        h.event(Event::Data(ConnId(2), vec![7; 10 * 1460]));
        assert_eq!(h.out.frames().len(), 3);
        h.out.wants_room = false;
        // The backend drains: the update does not fit and is owed.
        h.be.buffered.insert(C1, 0);
        h.event(Event::Drained(C1));
        assert_eq!(h.out.dropped, 1);
        assert!(h.out.wants_room);
        h.event(Event::Drained(C1));
        assert_eq!(
            h.out.dropped, 2,
            "the window 0 sent before is still the last one queued"
        );
        h.take();
        h.room();
        let r = h.take();
        assert_eq!(r.len(), 3);
        assert_eq!((r[0].dport, r[0].flags), (Some(40005), Some(ACK)));
        assert_eq!((r[0].ack, r[0].win), (Some(2), Some(16384)));
        let next = iss2.wrapping_add(1 + 3 * 1460);
        assert_eq!((r[1].dport, r[1].seq), (Some(40006), Some(next)));
        // A zero-window probe (zero length, one before rcv_nxt) gets the open window.
        h.send(&seg(1, iss.wrapping_add(1), ACK, &[]));
        let r = h.take();
        assert_eq!(r.len(), 1);
        assert_eq!(
            (r[0].flags, r[0].ack, r[0].win),
            (Some(ACK), Some(2), Some(16384))
        );
    }

    #[test]
    fn a_zero_length_segment_before_rcv_nxt_gets_an_ack() {
        let mut h = open();
        let iss = established(&mut h, &[2, 4, 5, 0xb4, 1, 3, 3, 7], 65535);
        let una = iss.wrapping_add(1);
        h.be.buffered.insert(C1, RCVBUF);
        h.send(&seg(2, una, ACK, b"abc"));
        assert_eq!(h.take()[0].win, Some(0));
        // The backend drained without a word: the guest's probe learns the window.
        h.be.buffered.insert(C1, 0);
        h.send(&seg(1, una, ACK, &[]));
        let r = h.take();
        assert_eq!(r.len(), 1);
        assert_eq!(
            (r[0].seq, r[0].ack, r[0].win),
            (Some(una), Some(2), Some(16384))
        );
        // A keepalive gets an ACK too; a plain ACK at rcv_nxt gets nothing.
        h.send(&seg(1, una, ACK, &[]));
        assert_eq!(h.take().len(), 1);
        h.send(&seg(2, una, ACK, &[]));
        assert!(h.take().is_empty());
    }

    #[test]
    fn on_room_goes_on_with_held_connections_in_id_order() {
        let mut h = open();
        h.out.cap = 4 * 1514;
        let ws = [2, 4, 5, 0xb4, 1, 3, 3, 7];
        let iss1 = established(&mut h, &ws, 65535);
        let iss2 = established_on(&mut h, 40006, ConnId(2), &ws, 65535);
        h.event(Event::Data(C1, vec![1; 6 * 1460]));
        h.event(Event::Data(ConnId(2), vec![2; 6 * 1460]));
        let r = h.take();
        assert_eq!(r.len(), 4);
        assert!(r.iter().all(|f| f.dport == Some(40005)));
        // The guest took the frames but sent no ACK: on_room alone goes on.
        h.room();
        let r = h.take();
        let got: Vec<(Option<u16>, Option<u32>)> = r.iter().map(|f| (f.dport, f.seq)).collect();
        let at = |iss: u32, n: u32| Some(iss.wrapping_add(1 + n * 1460));
        assert_eq!(
            got,
            [
                (Some(40005), at(iss1, 4)),
                (Some(40005), at(iss1, 5)),
                (Some(40006), at(iss2, 0)),
                (Some(40006), at(iss2, 1)),
            ]
        );
    }

    #[test]
    fn an_ack_above_a_go_back_cut_short_is_taken() {
        let mut h = open();
        h.out.cap = 4 * 1514;
        let iss = established(&mut h, &[2, 4, 5, 0xb4, 1, 3, 3, 7], 65535);
        let una = iss.wrapping_add(1);
        h.event(Event::Data(C1, vec![5; 4 * 1460]));
        assert_eq!(h.out.frames().len(), 4);
        // The guest takes two frames; the timer finds room for two resends only.
        h.out.take_front(2);
        h.advance(Duration::from_secs(1));
        let seqs: Vec<u32> = h
            .out
            .frames()
            .iter()
            .map(|f| parse(f).seq.unwrap())
            .collect();
        let at = |n: u32| una.wrapping_add(n * 1460);
        assert_eq!(seqs, [at(2), at(3), at(0), at(1)]);
        // The guest has every first copy and acknowledges all of them.
        h.take();
        h.send(&seg(2, at(4), ACK, &[]));
        assert_eq!(h.stack.queued_bytes(), 0);
        assert!(h.take().is_empty(), "nothing is sent again");
        assert_eq!(h.stack.next_deadline(), None);
        for _ in 0..60 {
            h.advance(Duration::from_secs(1));
        }
        assert!(h.take().is_empty());
        assert!(h.lines().is_empty());
        assert_eq!(h.stack.tcp_count(), 1);
    }

    #[test]
    fn sending_wraps_past_2_to_the_32() {
        // This seed's first ISS is 2^32 - 3058: the third segment crosses the wrap.
        let cfg = StackConfig {
            mac: DEFAULT_MAC,
            mtu: None,
            policy: Policy::open(),
            seed: 1_009_365,
        };
        let mut h = Harness::with_config(FakeBackend::default(), cfg);
        h.out.cap = 4 * 1514;
        let iss = established(&mut h, &[2, 4, 5, 0xb4, 1, 3, 3, 7], 65535);
        assert_eq!(iss, u32::MAX - 3057);
        let una = iss.wrapping_add(1);
        let at = |n: u32| una.wrapping_add(n * 1460);
        let data: Vec<u8> = (0..40 * 1024).map(|i| (i % 253) as u8).collect();
        h.event(Event::Data(C1, data.clone()));
        // A go-back cut short across the wrap, then an ACK past the rewound snd_nxt.
        h.out.take_front(2);
        h.advance(Duration::from_secs(1));
        let seqs: Vec<u32> = h
            .out
            .frames()
            .iter()
            .map(|f| parse(f).seq.unwrap())
            .collect();
        assert_eq!(seqs, [at(2), at(3), at(0), at(1)]);
        assert!(at(3) < at(2), "the fourth segment starts past the wrap");
        h.take();
        let mut got = data[..4 * 1460].to_vec();
        let mut rcv = at(4);
        for _ in 0..1000 {
            h.send(&seg(2, rcv, ACK, &[]));
            h.room();
            let r = h.take();
            if r.is_empty() {
                break;
            }
            for f in r {
                assert_eq!(f.flags.unwrap() & RST, 0);
                assert_eq!(f.seq, Some(rcv), "in order, nothing sent twice");
                got.extend_from_slice(&f.payload);
                rcv = rcv.wrapping_add(f.payload.len() as u32);
            }
        }
        assert!(got == data);
        assert_eq!(rcv, una.wrapping_add(data.len() as u32));
        assert_eq!((h.stack.queued_bytes(), h.stack.next_deadline()), (0, None));
        assert!(h.lines().is_empty());
    }

    #[test]
    fn a_fin_acknowledged_past_a_go_back_is_not_sent_again() {
        let mut h = open();
        h.out.cap = 3 * 1514;
        let iss = established(&mut h, &[2, 4, 5, 0xb4, 1, 3, 3, 7], 65535);
        let at = |n: u32| iss.wrapping_add(1 + n * 1460);
        h.event(Event::Data(C1, vec![5; 2 * 1460]));
        h.event(Event::End(C1));
        assert_eq!(h.out.frames().len(), 3, "two segments and the FIN");
        h.out.take_front(1);
        h.advance(Duration::from_secs(1));
        let seqs: Vec<u32> = h
            .out
            .frames()
            .iter()
            .map(|f| parse(f).seq.unwrap())
            .collect();
        assert_eq!(
            seqs,
            [at(1), at(2), at(0)],
            "the go-back stopped before the FIN"
        );
        h.take();
        // The guest acknowledges the data and the FIN: nothing goes again.
        h.send(&seg(2, at(2).wrapping_add(1), ACK, &[]));
        assert!(h.take().is_empty());
        h.send(&seg(2, at(2).wrapping_add(1), FIN | ACK, &[]));
        let r = h.take();
        assert_eq!((r.len(), r[0].flags, r[0].ack), (1, Some(ACK), Some(3)));
        assert_eq!(h.stack.tcp_count(), 0);
        assert_eq!(h.be.destroyed, [C1]);
    }

    #[test]
    fn a_backend_that_ignores_pause_is_reset() {
        let mut h = open();
        established(&mut h, &[2, 4, 5, 0xb4], 65535);
        h.event(Event::Data(C1, vec![1; SNDBUF_HIGH]));
        assert_eq!(h.be.paused, [C1]);
        h.take();
        // The read in progress when the pause came is taken.
        h.event(Event::Data(C1, vec![2; 1000]));
        assert!(h.take().is_empty());
        assert_eq!(h.stack.queued_bytes(), SNDBUF_HIGH + 1000);
        assert!(h.be.destroyed.is_empty());
        // One more: the backend ignored the pause.
        h.event(Event::Data(C1, vec![3; 1000]));
        let r = h.take();
        assert_eq!((r.len(), r[0].flags), (1, Some(RST | ACK)));
        assert_eq!(
            h.lines(),
            ["[net] tcp 93.184.215.14:80: the backend ignored pause, resetting"]
        );
        assert_eq!(h.be.destroyed, [C1]);
        assert_eq!(h.stack.tcp_count(), 0);
    }

    #[test]
    fn a_drained_send_queue_gives_its_memory_back() {
        let mut h = open();
        // MSS 65495 and window scale 7: the whole burst goes out at once.
        established(&mut h, &[2, 4, 0xff, 0xd7, 1, 3, 3, 7], 65535);
        h.event(Event::Data(C1, vec![1; 256 * 1024]));
        let r = h.take();
        let last = r.last().unwrap();
        let hi = last.seq.unwrap().wrapping_add(last.payload.len() as u32);
        h.send(&seg(2, hi, ACK, &[]));
        assert_eq!(h.stack.queued_bytes(), 0);
        let kept = h.stack.conns[&C1].sendq.capacity();
        assert!(kept <= KEEP_CAPACITY, "{kept} bytes kept");
    }

    #[test]
    fn one_late_read_is_allowed_per_pause() {
        let mut h = open();
        established(&mut h, &[2, 4, 5, 0xb4, 1, 3, 3, 7], 65535);
        for round in 1..=2 {
            h.event(Event::Data(C1, vec![1; SNDBUF_HIGH]));
            assert_eq!(h.be.paused.len(), round);
            h.event(Event::Data(C1, vec![2; 1000]));
            for _ in 0..10 {
                let r = h.take();
                let Some(last) = r.last() else { break };
                assert_eq!(last.flags.unwrap() & RST, 0, "round {round}");
                let hi = last.seq.unwrap().wrapping_add(last.payload.len() as u32);
                h.send(&seg(2, hi, ACK, &[]));
            }
            assert_eq!(h.be.resumed.len(), round);
        }
        assert!(h.lines().is_empty());
        assert!(h.be.destroyed.is_empty());
        assert_eq!(h.stack.tcp_count(), 1);
    }

    #[test]
    fn a_connect_that_never_answers_times_out() {
        let mut h = open();
        let t0 = h.now;
        h.send(&syn(40005, 1, &[]));
        assert_eq!(h.stack.next_deadline(), Some(t0 + Duration::from_secs(30)));
        h.advance(Duration::from_millis(29_999));
        assert!(h.take().is_empty());
        h.advance(Duration::from_millis(1));
        let r = h.take();
        assert_eq!(r.len(), 1);
        assert_eq!(
            (r[0].flags, r[0].seq, r[0].ack),
            (Some(RST | ACK), Some(0), Some(2))
        );
        assert_eq!(h.lines(), ["[net] tcp connect 93.184.215.14:80: timed out"]);
        assert_eq!(h.be.destroyed, [C1]);
        assert_eq!((h.stack.tcp_count(), h.stack.next_deadline()), (0, None));
        // A connect answered in time has no deadline left: the SYN-ACK's RTO follows.
        h.send(&syn(40006, 1, &[]));
        h.advance(Duration::from_secs(10));
        h.event(Event::Connected(ConnId(2)));
        assert_eq!(h.take()[0].flags, Some(SYN | ACK));
        assert_eq!(
            h.stack.next_deadline(),
            Some(h.now + Duration::from_secs(1))
        );
        h.advance(Duration::from_secs(1));
        assert_eq!(
            h.take()[0].flags,
            Some(SYN | ACK),
            "the SYN-ACK again, no reset"
        );
        assert_eq!(h.lines().len(), 1);
    }
}
