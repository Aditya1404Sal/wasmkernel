// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The network policy: one check the stack calls before every host connect, new UDP flow
//! and DNS answer.

use std::collections::HashSet;
use std::net::Ipv4Addr;

/// An IPv4 network: the address with its host bits cleared, and the prefix length.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Range {
    network: u32,
    prefix: u8,
}

impl Range {
    /// None above /32; the host bits of `addr` are cleared.
    pub fn new(addr: Ipv4Addr, prefix: u8) -> Option<Range> {
        if prefix > 32 {
            return None;
        }
        let mut r = Range { network: 0, prefix };
        r.network = u32::from(addr) & r.mask();
        Some(r)
    }

    /// `a.b.c.d/n`, or `a.b.c.d` as a /32.
    pub fn parse(s: &str) -> Result<Range, String> {
        let (addr, prefix) = match s.split_once('/') {
            Some((a, p)) => (
                a,
                p.parse::<u8>()
                    .map_err(|_| format!("bad prefix in {s:?}"))?,
            ),
            None => (s, 32),
        };
        let addr: Ipv4Addr = addr.parse().map_err(|_| format!("bad address in {s:?}"))?;
        Range::new(addr, prefix).ok_or_else(|| format!("prefix above 32 in {s:?}"))
    }

    pub fn contains(&self, a: Ipv4Addr) -> bool {
        u32::from(a) & self.mask() == self.network
    }

    fn mask(&self) -> u32 {
        u32::MAX
            .checked_shl(32 - u32::from(self.prefix))
            .unwrap_or(0)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Kind {
    Tcp,
    Udp,
    Dns,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Policy {
    /// Empty: every address.
    pub allow: Vec<Range>,
    /// Checked after `allow`.
    pub deny: Vec<Range>,
    /// Add the host's interface addresses when the network starts.
    pub deny_host_addresses: bool,
    /// A queries reach the backend's lookup.
    pub dns: bool,
    /// 10.0.2.2 is the host's 127.0.0.1.
    pub host_loopback: bool,
    /// Open TCP connections; None: no cap.
    pub max_tcp: Option<usize>,
    /// Open UDP flows; past it the least recently used closes. 0: none opens (port unreachable).
    pub max_udp_flows: usize,
    /// The receive queue's cap; the device takes at least four maximum frames (about 256 KiB).
    pub rx_queue_bytes: usize,
}

impl Policy {
    /// The CLI's policy: Node's reach.
    pub fn open() -> Policy {
        Policy {
            allow: Vec::new(),
            deny: Vec::new(),
            deny_host_addresses: false,
            dns: true,
            host_loopback: true,
            max_tcp: None,
            max_udp_flows: 256,
            rx_queue_bytes: 16 << 20,
        }
    }

    /// The library's preset: no private, loopback, link-local or special-use range, and no cloud
    /// platform address in public space.
    pub fn closed() -> Policy {
        const DENY: [&str; 17] = [
            "0.0.0.0/8",
            "10.0.0.0/8",
            "100.64.0.0/10",
            "127.0.0.0/8",
            "169.254.0.0/16",
            "172.16.0.0/12",
            "192.0.0.0/24",
            "192.0.2.0/24",
            "192.88.99.0/24",
            "192.168.0.0/16",
            "198.18.0.0/15",
            "198.51.100.0/24",
            "203.0.113.0/24",
            "224.0.0.0/4",
            "240.0.0.0/4",
            "255.255.255.255/32",
            // Azure's platform address (WireServer), reachable from inside an Azure VM only.
            "168.63.129.16/32",
        ];
        Policy {
            deny: DENY.iter().filter_map(|s| Range::parse(s).ok()).collect(),
            deny_host_addresses: true,
            host_loopback: false,
            max_tcp: Some(256),
            max_udp_flows: 64,
            rx_queue_bytes: 4 << 20,
            ..Policy::open()
        }
    }

    /// Port and kind do not change the answer yet.
    pub fn allows(&self, dst: Ipv4Addr, _port: u16, _kind: Kind) -> bool {
        (self.allow.is_empty() || self.allow.iter().any(|r| r.contains(dst)))
            && !self.deny.iter().any(|r| r.contains(dst))
    }

    /// What a backend may reach for an address the stack did not check (a name's, or one a sniffed
    /// name or a verdict gives): the host's loopback (0/8, 127/8) only with `host_loopback`.
    pub(crate) fn reaches(&self, dst: Ipv4Addr, port: u16, kind: Kind) -> bool {
        let local = matches!(dst.octets()[0], 0 | 127);
        (self.host_loopback || !local) && self.allows(dst, port, kind)
    }

    /// A /32 deny for each address, when `deny_host_addresses` is set.
    pub(crate) fn with_host_addresses(mut self, addrs: &[Ipv4Addr]) -> Policy {
        if self.deny_host_addresses {
            self.deny
                .extend(addrs.iter().filter_map(|a| Range::new(*a, 32)));
        }
        self
    }
}

/// Every IPv4 address of the host's interfaces, loopback included; empty on an error.
pub(crate) fn host_addresses() -> Vec<Ipv4Addr> {
    let mut out = Vec::new();
    let mut head: *mut libc::ifaddrs = std::ptr::null_mut();
    // SAFETY: `head` is a valid out-pointer; on success the list is freed below.
    if unsafe { libc::getifaddrs(&mut head) } != 0 {
        return out;
    }
    let mut cur = head;
    while !cur.is_null() {
        // SAFETY: `cur` is a node of the list `getifaddrs` returned, alive until `freeifaddrs`.
        let ifa = unsafe { &*cur };
        let sa = ifa.ifa_addr;
        // SAFETY: a non-null `ifa_addr` points to a sockaddr; for AF_INET it is a sockaddr_in.
        if !sa.is_null() && i32::from(unsafe { (*sa).sa_family }) == libc::AF_INET {
            // SAFETY: the family check above makes this a sockaddr_in.
            let sin = unsafe { &*(sa as *const libc::sockaddr_in) };
            out.push(Ipv4Addr::from(u32::from_be(sin.sin_addr.s_addr)));
        }
        cur = ifa.ifa_next;
    }
    // SAFETY: `head` came from a successful `getifaddrs` and is freed once.
    unsafe { libc::freeifaddrs(head) };
    out
}

pub(crate) const MAX_LOGGED: usize = 1024;

/// The refused (kind, address, port) triples already logged, bounded.
pub(crate) struct Refusals(HashSet<(Kind, Ipv4Addr, u16)>);

impl Refusals {
    pub(crate) fn new() -> Refusals {
        Refusals(HashSet::new())
    }

    /// True the first time a triple is seen; false after, and for every new one past MAX_LOGGED.
    pub(crate) fn first(&mut self, kind: Kind, dst: Ipv4Addr, port: u16) -> bool {
        self.0.len() < MAX_LOGGED && self.0.insert((kind, dst, port))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::net::Ipv4Addr;

    fn ip(s: &str) -> Ipv4Addr {
        s.parse().unwrap()
    }

    #[test]
    fn ranges_parse_and_contain() {
        let r = Range::parse("10.0.0.0/8").unwrap();
        assert!(r.contains(ip("10.255.255.255")));
        assert!(!r.contains(ip("11.0.0.0")));
        assert_eq!(
            Range::parse("1.2.3.4").unwrap(),
            Range::new(ip("1.2.3.4"), 32).unwrap()
        );
        let all = Range::parse("0.0.0.0/0").unwrap();
        assert!(all.contains(ip("255.255.255.255")) && all.contains(ip("0.0.0.0")));
        assert_eq!(Range::new(ip("10.1.2.3"), 8).unwrap(), r);
        for bad in ["1.2.3.4/33", "1.2.3/8", "x"] {
            assert!(Range::parse(bad).is_err(), "{bad}");
        }
        assert!(Range::new(ip("1.2.3.4"), 33).is_none());
    }

    const KINDS: [Kind; 3] = [Kind::Tcp, Kind::Udp, Kind::Dns];

    #[test]
    fn the_open_policy_is_nodes() {
        let p = Policy::open();
        assert!(p.allow.is_empty() && p.deny.is_empty());
        assert!(!p.deny_host_addresses && p.dns && p.host_loopback);
        assert_eq!(p.max_tcp, None);
        assert_eq!(p.max_udp_flows, 256);
        assert_eq!(p.rx_queue_bytes, 16 << 20);
        for a in [
            "169.254.169.254",
            "127.0.0.1",
            "10.1.1.1",
            "192.168.1.1",
            "8.8.8.8",
        ] {
            for k in KINDS {
                assert!(p.allows(ip(a), 80, k), "{a} {k:?}");
            }
        }
    }

    #[test]
    fn the_closed_preset_denies_every_listed_range() {
        let p = Policy::closed();
        let listed = [
            "0.0.0.0/8",
            "10.0.0.0/8",
            "100.64.0.0/10",
            "127.0.0.0/8",
            "169.254.0.0/16",
            "172.16.0.0/12",
            "192.0.0.0/24",
            "192.0.2.0/24",
            "192.88.99.0/24",
            "192.168.0.0/16",
            "198.18.0.0/15",
            "198.51.100.0/24",
            "203.0.113.0/24",
            "224.0.0.0/4",
            "240.0.0.0/4",
            "255.255.255.255/32",
            "168.63.129.16/32",
        ];
        let want: Vec<Range> = listed.iter().map(|s| Range::parse(s).unwrap()).collect();
        assert_eq!(p.deny, want);
        for r in &want {
            let first = Ipv4Addr::from(r.network);
            let last = Ipv4Addr::from(r.network | !r.mask());
            for a in [first, last] {
                assert!(!p.allows(a, 80, Kind::Tcp), "{a}");
            }
        }
        for a in [
            "8.8.8.8",
            "1.1.1.1",
            "100.63.255.255",
            "100.128.0.0",
            "172.32.0.0",
        ] {
            assert!(p.allows(ip(a), 80, Kind::Tcp), "{a}");
        }
        // Cloud platform addresses: Azure's WireServer, Alibaba Cloud's metadata service.
        for a in ["168.63.129.16", "100.100.100.200"] {
            for k in KINDS {
                assert!(!p.allows(ip(a), 80, k), "{a} {k:?}");
                assert!(Policy::open().allows(ip(a), 80, k), "{a} {k:?}");
            }
        }
        assert!(p.allow.is_empty() && p.deny_host_addresses && p.dns && !p.host_loopback);
        assert_eq!(p.max_tcp, Some(256));
        assert_eq!(p.max_udp_flows, 64);
        assert_eq!(p.rx_queue_bytes, 4 << 20);
    }

    #[test]
    fn allow_is_checked_before_deny() {
        let mut p = Policy::open();
        p.allow = vec![Range::parse("93.184.0.0/16").unwrap()];
        p.deny = vec![Range::parse("93.184.215.0/24").unwrap()];
        assert!(p.allows(ip("93.184.1.1"), 80, Kind::Tcp));
        assert!(!p.allows(ip("93.184.215.14"), 80, Kind::Tcp));
        assert!(!p.allows(ip("8.8.8.8"), 80, Kind::Tcp));
    }

    #[test]
    fn host_addresses_are_denied_once_added() {
        let a = ip("8.8.4.4");
        assert!(
            !Policy::closed()
                .with_host_addresses(&[a])
                .allows(a, 80, Kind::Tcp)
        );
        assert!(
            Policy::open()
                .with_host_addresses(&[a])
                .allows(a, 80, Kind::Tcp)
        );
    }

    #[test]
    fn host_addresses_include_loopback() {
        assert!(host_addresses().contains(&ip("127.0.0.1")));
    }

    #[test]
    fn refusals_are_logged_once_and_bounded() {
        let mut r = Refusals::new();
        let a = ip("1.2.3.4");
        assert!(r.first(Kind::Tcp, a, 80));
        assert!(!r.first(Kind::Tcp, a, 80));
        assert!(r.first(Kind::Udp, a, 80));
        for i in 0..MAX_LOGGED as u16 {
            r.first(Kind::Tcp, a, 1000 + i);
        }
        assert!(!r.first(Kind::Tcp, ip("9.9.9.9"), 1));
    }
}
