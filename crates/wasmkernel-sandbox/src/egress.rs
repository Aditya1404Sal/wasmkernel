// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Egress rules and the sandbox's network: a closed `Net` whose name policy asks the config's egress.

use std::fmt;
use std::sync::Arc;

use wasmkernel::{
    NamePolicy, Net, NetBackendKind, Policy, PolicyInfo, SniffProtocol, Transport, Verdict,
};

use crate::config::Config;

/// What a guest connection or DNS lookup may reach.
#[derive(Clone, Default)]
pub enum Egress {
    /// Nothing, and no DNS.
    #[default]
    None,
    /// Names, exact or `*.` for subdomains, case-insensitive; any port and scheme. A lookup of
    /// another name is NXDOMAIN and never reaches the host's resolver.
    AllowHosts(Vec<String>),
    /// Asked for each connection and each DNS lookup (scheme "dns"); false refuses, and a refused
    /// lookup is NXDOMAIN. Runs on the machine's `net-policy` threads: it must not block and must
    /// not do a lookup.
    Policy(Arc<dyn Fn(&EgressRequest<'_>) -> bool + Send + Sync>),
}

impl Egress {
    pub fn allow_hosts<I: IntoIterator<Item = S>, S: Into<String>>(hosts: I) -> Egress {
        Egress::AllowHosts(hosts.into_iter().map(Into::into).collect())
    }

    fn allows(&self, req: &EgressRequest<'_>) -> bool {
        match self {
            Egress::None => false,
            Egress::AllowHosts(hosts) => hosts.iter().any(|h| host_matches(h, req.host)),
            Egress::Policy(f) => f(req),
        }
    }
}

impl fmt::Debug for Egress {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Egress::None => f.write_str("None"),
            Egress::AllowHosts(h) => f.debug_tuple("AllowHosts").field(h).finish(),
            Egress::Policy(_) => f.write_str("Policy(..)"),
        }
    }
}

/// One connection or DNS lookup the guest asks for.
#[derive(Debug, Clone, Copy)]
#[non_exhaustive]
pub struct EgressRequest<'a> {
    /// "https" (sniffed TLS name), "http" (sniffed Host), "tcp" or "udp" (looked-up name), or
    /// "dns" (a lookup of `host`, port 0).
    pub scheme: &'a str,
    pub host: &'a str,
    pub port: u16,
    /// The owner's save key; empty for the base's `prepare`.
    pub owner: &'a str,
    /// Empty for the base's `prepare`.
    pub sandbox: &'a str,
}

fn host_matches(pattern: &str, host: &str) -> bool {
    let (pattern, host) = (pattern.to_ascii_lowercase(), host.to_ascii_lowercase());
    match pattern.strip_prefix("*.") {
        Some(suffix) => host
            .strip_suffix(suffix)
            .is_some_and(|rest| rest.len() > 1 && rest.ends_with('.')),
        None => pattern == host,
    }
}

/// Asks the egress by the sniffed name, else by the looked-up name (a lookup's own name); no
/// name, or a transport this library does not know, refuses unasked.
pub(crate) fn decide(egress: &Egress, info: &PolicyInfo, owner: &str, sandbox: &str) -> Verdict {
    let (scheme, host) = match (
        info.protocol,
        info.name.as_deref(),
        info.dns_name.as_deref(),
    ) {
        (Some(SniffProtocol::Tls), Some(name), _) => ("https", name),
        (Some(SniffProtocol::Http), Some(name), _) => ("http", name),
        (_, _, Some(name)) => match info.transport {
            Transport::Tcp => ("tcp", name),
            Transport::Udp => ("udp", name),
            Transport::Dns => ("dns", name),
            _ => return Verdict::Refuse,
        },
        _ => return Verdict::Refuse,
    };
    let req = EgressRequest {
        scheme,
        host,
        port: info.port,
        owner,
        sandbox,
    };
    if egress.allows(&req) {
        Verdict::Allow
    } else {
        Verdict::Refuse
    }
}

/// The sandbox's network: direct backend, closed, capped; connects by the sniffed name, so a rule by
/// name binds the first request of a connection (not later ones). `owner` is the owner's save key.
pub(crate) fn net(cfg: &Config, owner: &str, sandbox: &str) -> Net {
    let policy = Policy {
        max_tcp: Some(cfg.limits.net_max_connections),
        max_udp_flows: 16,
        rx_queue_bytes: 4 << 20,
        dns: !matches!(cfg.egress, Egress::None),
        ..Policy::closed()
    };
    let (egress, owner, sandbox) = (cfg.egress.clone(), owner.to_string(), sandbox.to_string());
    let mut name_policy = NamePolicy::new(move |info| decide(&egress, info, &owner, &sandbox));
    name_policy.connect_by_name = true;
    Net {
        name_policy: Some(name_policy),
        ..Net::new(NetBackendKind::Direct, policy)
    }
}

#[cfg(test)]
mod tests {
    use std::sync::atomic::{AtomicUsize, Ordering};

    use super::*;

    fn info(
        transport: Transport,
        port: u16,
        protocol: Option<SniffProtocol>,
        name: Option<&str>,
        dns_name: Option<&str>,
    ) -> PolicyInfo {
        let mut i = PolicyInfo::new(transport, "93.184.216.34".parse().unwrap(), port);
        i.dns_name = dns_name.map(String::from);
        i.protocol = protocol;
        i.name = name.map(String::from);
        i
    }

    #[test]
    fn allow_hosts_matches_exact_and_star_subdomains() {
        let e = Egress::allow_hosts(["dl-cdn.alpinelinux.org", "*.example.com"]);
        let ask = |host, port, scheme| {
            let info = match scheme {
                "tcp" => info(Transport::Tcp, port, None, None, Some(host)),
                "dns" => info(Transport::Dns, port, None, None, Some(host)),
                _ => info(
                    Transport::Tcp,
                    port,
                    Some(SniffProtocol::Tls),
                    Some(host),
                    None,
                ),
            };
            decide(&e, &info, "o", "s")
        };
        assert_eq!(ask("DL-CDN.alpinelinux.org", 22, "tcp"), Verdict::Allow);
        assert_eq!(ask("a.example.com", 443, "https"), Verdict::Allow);
        assert_eq!(ask("example.com", 443, "https"), Verdict::Refuse);
        assert_eq!(
            ask("x.dl-cdn.alpinelinux.org", 443, "https"),
            Verdict::Refuse
        );
        // A lookup of a name it would never allow is refused (NXDOMAIN).
        assert_eq!(ask("dl-cdn.alpinelinux.org", 0, "dns"), Verdict::Allow);
        assert_eq!(ask("b.example.com", 0, "dns"), Verdict::Allow);
        assert_eq!(ask("data.attacker.example", 0, "dns"), Verdict::Refuse);
    }

    #[test]
    fn the_request_is_built_like_part_1s_decide() {
        let seen = Arc::new(std::sync::Mutex::new(Vec::new()));
        let calls = Arc::new(AtomicUsize::new(0));
        let (s, c) = (seen.clone(), calls.clone());
        let e = Egress::Policy(Arc::new(move |r| {
            c.fetch_add(1, Ordering::SeqCst);
            s.lock().unwrap().push(format!(
                "{}|{}|{}|{}|{}",
                r.scheme, r.host, r.port, r.owner, r.sandbox
            ));
            true
        }));
        let ask = |i: PolicyInfo| decide(&e, &i, "key", "box");
        let tls = info(
            Transport::Tcp,
            443,
            Some(SniffProtocol::Tls),
            Some("a.org"),
            None,
        );
        let http = info(
            Transport::Tcp,
            80,
            Some(SniffProtocol::Http),
            Some("b.org"),
            None,
        );
        let tcp = info(Transport::Tcp, 22, None, None, Some("c.org"));
        let udp = info(Transport::Udp, 53, None, None, Some("d.org"));
        let mut dns = info(Transport::Dns, 0, None, None, Some("e.org"));
        dns.host = std::net::Ipv4Addr::UNSPECIFIED;
        for i in [tls, http, tcp, udp, dns] {
            assert_eq!(ask(i), Verdict::Allow);
        }
        assert_eq!(
            *seen.lock().unwrap(),
            [
                "https|a.org|443|key|box",
                "http|b.org|80|key|box",
                "tcp|c.org|22|key|box",
                "udp|d.org|53|key|box",
                "dns|e.org|0|key|box"
            ]
        );
        let before = calls.load(Ordering::SeqCst);
        assert_eq!(
            ask(info(Transport::Tcp, 443, None, None, None)),
            Verdict::Refuse
        );
        let no_sni = info(Transport::Tcp, 443, Some(SniffProtocol::Tls), None, None);
        assert_eq!(ask(no_sni), Verdict::Refuse);
        assert_eq!(calls.load(Ordering::SeqCst), before);
    }

    #[test]
    fn the_net_is_closed_and_capped() {
        let mut cfg = Config::default();
        cfg.limits.net_max_connections = 64;
        cfg.egress = Egress::allow_hosts(["x.org"]);
        let n = net(&cfg, "k", "s");
        assert_eq!(n.backend, NetBackendKind::Direct);
        assert_eq!(n.policy.max_tcp, Some(64));
        assert_eq!(
            (n.policy.max_udp_flows, n.policy.rx_queue_bytes),
            (16, 4 << 20)
        );
        assert!(n.policy.dns && !n.policy.host_loopback && n.policy.deny_host_addresses);
        assert_eq!(n.policy.deny, Policy::closed().deny);
        assert!(n.routes.is_empty());
        assert!(n.name_policy.as_ref().unwrap().connect_by_name);
        cfg.egress = Egress::None;
        assert!(!net(&cfg, "k", "s").policy.dns);
    }
}
