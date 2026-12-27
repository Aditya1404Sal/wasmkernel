// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Name lookups over HTTPS (RFC 8484), for a pod whose workers may connect to ports 80 and 443
//! only. A worker or builder with `[sandboxes] doh` URLs sends each A query to them in order until
//! one answers, and sets that as the core's resolver before any machine starts. The DNS messages
//! are coded here: one question out, the answer section's A records back.

use std::net::Ipv4Addr;
use std::sync::OnceLock;
use std::time::Duration;

use axum::http::Uri;
use wasmkernel::LookupError;

/// How long one request to one URL may take.
pub const REQUEST_TIME: Duration = Duration::from_secs(5);
/// The largest answer read.
const BODY_LIMIT: u64 = 64 * 1024;
const MEDIA: &str = "application/dns-message";
const TYPE_A: u16 = 1;
const CLASS_IN: u16 = 1;
/// The longest name on the wire, its root label included.
const MAX_NAME: usize = 255;
/// The most compression pointers one name may follow.
const MAX_JUMPS: usize = 64;

/// The refusal of a `[sandboxes] doh` URL that a confined worker could not use.
pub fn check_url(url: &str) -> Result<(), String> {
    let uri: Uri = url.parse().map_err(|e| format!("not a URL: {e}"))?;
    if uri.scheme_str() != Some("https") {
        return Err("not https".into());
    }
    let Some(authority) = uri.authority() else {
        return Err("no host".into());
    };
    if authority.as_str().contains('@') {
        return Err("it names a user, which a resolver is not sent".into());
    }
    if authority.host().parse::<Ipv4Addr>().is_err() {
        return Err(
            "its host is not an IPv4 address; a name would need DNS to reach the resolver".into(),
        );
    }
    match authority.port_u16() {
        Some(port) if port != 443 => Err(format!(
            "port {port} is not 443: a confined worker may connect to ports 80 and 443 only"
        )),
        _ => Ok(()),
    }
}

/// What a resolver answered.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Found {
    Addrs(Vec<Ipv4Addr>),
    NotFound,
}

/// The resolvers of a pod, asked in order.
pub struct Doh {
    urls: Vec<String>,
    agent: ureq::Agent,
}

impl Doh {
    /// `urls` with the compiled-in web roots, `REQUEST_TIME` per request.
    pub fn new(urls: Vec<String>) -> Doh {
        Doh::with(urls, REQUEST_TIME, ureq::tls::TlsConfig::default())
    }

    fn with(urls: Vec<String>, time: Duration, tls: ureq::tls::TlsConfig) -> Doh {
        let agent = ureq::Agent::config_builder()
            .http_status_as_error(false)
            .timeout_global(Some(time))
            .max_redirects(0)
            .proxy(None)
            .tls_config(tls)
            .build()
            .new_agent();
        Doh { urls, agent }
    }

    /// The IPv4 addresses of `name`, or why there are none.
    pub fn lookup(&self, name: &str) -> Result<Vec<Ipv4Addr>, LookupError> {
        // As getaddrinfo: a literal is its own address.
        if let Ok(addr) = name.parse::<Ipv4Addr>() {
            return Ok(vec![addr]);
        }
        let Some((msg, question)) = query(name) else {
            return Err(LookupError::NotFound);
        };
        let mut failed = Vec::new();
        for url in &self.urls {
            match self.ask(url, &msg, &question) {
                Ok(Found::Addrs(addrs)) => return Ok(addrs),
                Ok(Found::NotFound) => return Err(LookupError::NotFound),
                Err(why) => failed.push(format!("{url}: {why}")),
            }
        }
        Err(LookupError::Failed(failed.join("; ")))
    }

    /// The answer of `url` to the query `msg` of `question`.
    fn ask(&self, url: &str, msg: &[u8], question: &[u8]) -> Result<Found, String> {
        let mut answer = (self.agent.post(url))
            .header("content-type", MEDIA)
            .header("accept", MEDIA)
            .send(msg)
            .map_err(|e| e.to_string())?;
        if answer.status() != 200 {
            return Err(format!("HTTP {}", answer.status().as_u16()));
        }
        let media = (answer.headers().get("content-type"))
            .and_then(|v| v.to_str().ok())
            .unwrap_or("");
        let essence = media.split(';').next().unwrap_or("").trim();
        if !essence.eq_ignore_ascii_case(MEDIA) {
            return Err(format!("content type {media:?}"));
        }
        let body = (answer.body_mut().with_config())
            .limit(BODY_LIMIT)
            .read_to_vec()
            .map_err(|e| e.to_string())?;
        reply(question, &body)
    }
}

/// An A query for `name`, id 0, recursion desired; and its question's name as it is on the wire,
/// in lower case. None for a name that DNS cannot carry.
fn query(name: &str) -> Option<(Vec<u8>, Vec<u8>)> {
    let name = name.strip_suffix('.').unwrap_or(name);
    let mut wire = Vec::new();
    for label in name.split('.') {
        if label.is_empty() || label.len() > 63 || !label.bytes().all(|b| b.is_ascii_graphic()) {
            return None;
        }
        wire.push(label.len() as u8);
        wire.extend(label.bytes().map(|b| b.to_ascii_lowercase()));
    }
    wire.push(0);
    if wire.len() > MAX_NAME {
        return None;
    }
    let mut msg = vec![0, 0, 0x01, 0x00, 0, 1, 0, 0, 0, 0, 0, 0];
    msg.extend(&wire);
    msg.extend([0, TYPE_A as u8, 0, CLASS_IN as u8]);
    Some((msg, wire))
}

/// The name at `at` in `msg`, in lower case, and where what follows it starts. Pointers are
/// followed a bounded number of times, and the name may not grow past 255 bytes.
fn name_at(msg: &[u8], mut at: usize) -> Option<(Vec<u8>, usize)> {
    let (mut name, mut after, mut jumps) = (Vec::new(), None, 0);
    loop {
        let len = usize::from(*msg.get(at)?);
        match len & 0xC0 {
            0 if len == 0 => {
                name.push(0);
                return Some((name, after.unwrap_or(at + 1)));
            }
            0 => {
                let label = msg.get(at + 1..at + 1 + len)?;
                name.push(len as u8);
                name.extend(label.iter().map(u8::to_ascii_lowercase));
                if name.len() >= MAX_NAME {
                    return None;
                }
                at += 1 + len;
            }
            0xC0 => {
                let low = usize::from(*msg.get(at + 1)?);
                after.get_or_insert(at + 2);
                jumps += 1;
                if jumps > MAX_JUMPS {
                    return None;
                }
                at = ((len & 0x3F) << 8) | low;
            }
            _ => return None,
        }
    }
}

/// What the message `msg` answers to the A query of `question`, or why it answers nothing.
fn reply(question: &[u8], msg: &[u8]) -> Result<Found, String> {
    let malformed = || "a malformed answer".to_string();
    let u16_at = |at: usize| {
        msg.get(at..at + 2)
            .map(|b| u16::from_be_bytes([b[0], b[1]]))
    };
    let (Some(id), Some(flags), Some(questions), Some(answers)) =
        (u16_at(0), u16_at(2), u16_at(4), u16_at(6))
    else {
        return Err(malformed());
    };
    if id != 0 || flags & 0x8000 == 0 || (flags >> 11) & 0xF != 0 {
        return Err("not an answer to an A query of id 0".into());
    }
    if flags & 0x0200 != 0 {
        return Err("a truncated answer".into());
    }
    let (name, at) = name_at(msg, 12).ok_or_else(malformed)?;
    if questions != 1
        || name != question
        || u16_at(at) != Some(TYPE_A)
        || u16_at(at + 2) != Some(CLASS_IN)
    {
        return Err("an answer to another question".into());
    }
    match flags & 0xF {
        0 => {}
        3 => return Ok(Found::NotFound),
        n => return Err(format!("rcode {n}")),
    }
    let (mut at, mut addrs) = (at + 4, Vec::new());
    for _ in 0..answers {
        let (_, after) = name_at(msg, at).ok_or_else(malformed)?;
        let (Some(kind), Some(class), Some(len)) =
            (u16_at(after), u16_at(after + 2), u16_at(after + 8))
        else {
            return Err(malformed());
        };
        let data = (msg.get(after + 10..after + 10 + usize::from(len))).ok_or_else(malformed)?;
        if (kind, class) == (TYPE_A, CLASS_IN) {
            let &[a, b, c, d] = data else {
                return Err(malformed());
            };
            addrs.push(Ipv4Addr::new(a, b, c, d));
        }
        at = after + 10 + usize::from(len);
    }
    Ok(match addrs.is_empty() {
        true => Found::NotFound,
        false => Found::Addrs(addrs),
    })
}

static DOH: OnceLock<Doh> = OnceLock::new();

/// Makes the resolvers of `urls`, if any, this process's: the core's lookups go to them.
pub fn install(urls: &[String]) -> Result<(), String> {
    if urls.is_empty() {
        return Ok(());
    }
    let set = DOH.set(Doh::new(urls.to_vec())).is_ok() && wasmkernel::set_resolver(resolve).is_ok();
    match set {
        true => Ok(()),
        false => Err("a resolver was set already in this process".into()),
    }
}

fn resolve(name: &str) -> Result<Vec<Ipv4Addr>, LookupError> {
    match DOH.get() {
        Some(doh) => doh.lookup(name),
        None => Err(LookupError::Failed("no resolver over HTTPS".into())),
    }
}

/// A lookup as this process's machines make it: over HTTPS when `install` set resolvers, else by
/// the host's resolver.
pub fn lookup(name: &str) -> Result<Vec<Ipv4Addr>, LookupError> {
    if let Some(doh) = DOH.get() {
        return doh.lookup(name);
    }
    let addrs = std::net::ToSocketAddrs::to_socket_addrs(&(name, 0))
        .map_err(|e| LookupError::Failed(e.to_string()))?;
    let v4: Vec<Ipv4Addr> = (addrs.filter_map(|a| match a.ip() {
        std::net::IpAddr::V4(ip) => Some(ip),
        std::net::IpAddr::V6(_) => None,
    }))
    .collect();
    match v4.is_empty() {
        true => Err(LookupError::NotFound),
        false => Ok(v4),
    }
}

#[cfg(test)]
mod tests {
    use std::io::{Read, Write};
    use std::net::{TcpListener, TcpStream};
    use std::sync::Arc;
    use std::time::Instant;

    use tokio_rustls::rustls::{ServerConfig, ServerConnection, StreamOwned};

    use super::*;

    /// What a stub resolver does with a query.
    enum Says {
        /// Status, content type and body.
        Answer(u16, &'static str, Vec<u8>),
        /// Nothing, for longer than any test waits.
        Hang,
    }

    /// An HTTPS resolver on 127.0.0.1 whose certificate only `tls()` trusts.
    struct Stub {
        url: String,
    }

    struct Cert {
        config: Arc<ServerConfig>,
        root: Vec<u8>,
    }

    fn cert() -> &'static Cert {
        static CERT: OnceLock<Cert> = OnceLock::new();
        CERT.get_or_init(|| {
            let made = rcgen::generate_simple_self_signed(vec!["127.0.0.1".to_string()]).unwrap();
            let dir = std::env::temp_dir().join(format!("wks-doh-{}", std::process::id()));
            std::fs::create_dir_all(&dir).unwrap();
            let (crt, key) = (dir.join("doh.crt"), dir.join("doh.key"));
            std::fs::write(&crt, made.cert.pem()).unwrap();
            std::fs::write(&key, made.signing_key.serialize_pem()).unwrap();
            let config = crate::tls::server_config(&crt, &key).unwrap();
            let _ = std::fs::remove_dir_all(&dir);
            Cert {
                config,
                root: made.cert.der().to_vec(),
            }
        })
    }

    fn tls() -> ureq::tls::TlsConfig {
        let root = ureq::tls::Certificate::from_der(&cert().root).to_owned();
        ureq::tls::TlsConfig::builder()
            .root_certs(ureq::tls::RootCerts::new_with_certs(&[root]))
            .build()
    }

    fn stub(says: impl Fn(&[u8]) -> Says + Send + Sync + 'static) -> Stub {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let url = format!("https://{}/dns-query", listener.local_addr().unwrap());
        let says = Arc::new(says);
        std::thread::spawn(move || {
            for tcp in listener.incoming().flatten() {
                let says = says.clone();
                std::thread::spawn(move || serve(tcp, &*says));
            }
        });
        Stub { url }
    }

    /// One request: a POST of a DNS message, else 400.
    fn serve(tcp: TcpStream, says: &(dyn Fn(&[u8]) -> Says + Send + Sync)) {
        let conn = ServerConnection::new(cert().config.clone()).unwrap();
        let mut tls = StreamOwned::new(conn, tcp);
        let mut got = Vec::new();
        let mut chunk = [0u8; 4096];
        let (head, body_len) = loop {
            let Ok(n) = tls.read(&mut chunk) else { return };
            if n == 0 {
                return;
            }
            got.extend_from_slice(&chunk[..n]);
            let mut headers = [httparse::EMPTY_HEADER; 32];
            let mut req = httparse::Request::new(&mut headers);
            if let Ok(httparse::Status::Complete(head)) = req.parse(&got) {
                let header = |name: &str| {
                    req.headers
                        .iter()
                        .find(|h| h.name.eq_ignore_ascii_case(name))
                        .map(|h| String::from_utf8_lossy(h.value).into_owned())
                };
                let ok = req.method == Some("POST")
                    && header("content-type").as_deref() == Some(MEDIA)
                    && header("accept").as_deref() == Some(MEDIA);
                let len = header("content-length").and_then(|l| l.parse::<usize>().ok());
                break (head, ok.then_some(len).flatten());
            }
        };
        let Some(body_len) = body_len else {
            let _ = tls.write_all(b"HTTP/1.1 400 Bad\r\ncontent-length: 0\r\n\r\n");
            return;
        };
        while got.len() < head + body_len {
            match tls.read(&mut chunk) {
                Ok(0) | Err(_) => return,
                Ok(n) => got.extend_from_slice(&chunk[..n]),
            }
        }
        match says(&got[head..head + body_len]) {
            Says::Hang => std::thread::sleep(Duration::from_secs(30)),
            Says::Answer(status, media, body) => {
                let head = format!(
                    "HTTP/1.1 {status} X\r\ncontent-type: {media}\r\ncontent-length: {}\r\n\
                     connection: close\r\n\r\n",
                    body.len()
                );
                let _ = tls.write_all(head.as_bytes());
                let _ = tls.write_all(&body);
                let _ = tls.flush();
                tls.conn.send_close_notify();
                let _ = tls.flush();
            }
        }
    }

    /// The answer to `query` with `rcode`: a CNAME, then an A record of each of `addrs`.
    fn answer(query: &[u8], rcode: u16, addrs: &[[u8; 4]]) -> Vec<u8> {
        let count = if addrs.is_empty() { 0 } else { addrs.len() + 1 };
        let mut msg = vec![0, 0];
        msg.extend((0x8180 | rcode).to_be_bytes());
        msg.extend([0, 1]);
        msg.extend((count as u16).to_be_bytes());
        msg.extend([0, 0, 0, 0]);
        msg.extend(&query[12..]);
        if !addrs.is_empty() {
            // The question's name (a pointer to 12) is a CNAME of "edge" under it.
            msg.extend([0xC0, 12, 0, 5, 0, 1, 0, 0, 0, 60, 0, 7, 4]);
            msg.extend(b"edge");
            msg.extend([0xC0, 12]);
        }
        for a in addrs {
            msg.extend([0xC0, 12, 0, 1, 0, 1, 0, 0, 0, 60, 0, 4]);
            msg.extend(a);
        }
        msg
    }

    fn doh(urls: &[&Stub], time: Duration) -> Doh {
        Doh::with(urls.iter().map(|s| s.url.clone()).collect(), time, tls())
    }

    fn rcode(n: u16) -> Stub {
        stub(move |q| Says::Answer(200, MEDIA, answer(q, n, &[])))
    }

    #[test]
    fn an_a_answer_gives_all_its_addresses() {
        let s = stub(|q| Says::Answer(200, MEDIA, answer(q, 0, &[[192, 0, 2, 1], [192, 0, 2, 2]])));
        let got = doh(&[&s], REQUEST_TIME).lookup("Example.COM.");
        assert_eq!(
            got,
            Ok(vec![
                Ipv4Addr::new(192, 0, 2, 1),
                Ipv4Addr::new(192, 0, 2, 2)
            ])
        );
    }

    #[test]
    fn nxdomain_or_no_a_record_is_not_found() {
        let nx = rcode(3);
        assert_eq!(
            doh(&[&nx], REQUEST_TIME).lookup("gone.example"),
            Err(LookupError::NotFound)
        );
        let empty = rcode(0);
        assert_eq!(
            doh(&[&empty], REQUEST_TIME).lookup("bare.example"),
            Err(LookupError::NotFound)
        );
    }

    #[test]
    fn a_servfail_from_the_first_url_asks_the_second() {
        let (bad, good) = (
            rcode(2),
            stub(|q| Says::Answer(200, MEDIA, answer(q, 0, &[[198, 51, 100, 7]]))),
        );
        assert_eq!(
            doh(&[&bad, &good], REQUEST_TIME).lookup("example.org"),
            Ok(vec![Ipv4Addr::new(198, 51, 100, 7)])
        );
    }

    #[test]
    fn a_non_200_another_type_or_another_question_tries_the_next_then_fails() {
        let not_ok = stub(|q| Says::Answer(503, MEDIA, answer(q, 0, &[[192, 0, 2, 1]])));
        let html = stub(|q| Says::Answer(200, "text/html", answer(q, 0, &[[192, 0, 2, 1]])));
        let other = stub(|_| {
            let (q, _) = query("other.example").unwrap();
            Says::Answer(200, MEDIA, answer(&q, 0, &[[192, 0, 2, 1]]))
        });
        let refused = rcode(5);
        let got = doh(&[&not_ok, &html, &other, &refused], REQUEST_TIME).lookup("example.net");
        let Err(LookupError::Failed(why)) = got else {
            panic!("{got:?}")
        };
        let parts: Vec<&str> = why.split("; ").collect();
        assert_eq!(parts.len(), 4, "{why}");
        for (part, says) in parts.iter().zip([
            "HTTP 503",
            "content type \"text/html\"",
            "an answer to another question",
            "rcode 5",
        ]) {
            assert!(part.ends_with(says), "{part}");
        }
    }

    #[test]
    fn an_answer_over_64_kib_is_not_read() {
        let big = stub(|q| {
            let mut a = answer(q, 0, &[[192, 0, 2, 1]]);
            a.resize(64 * 1024 + 1, 0);
            Says::Answer(200, MEDIA, a)
        });
        let got = doh(&[&big], REQUEST_TIME).lookup("example.com");
        assert!(
            matches!(&got, Err(LookupError::Failed(why)) if why.contains("limit")),
            "{got:?}"
        );
    }

    #[test]
    fn a_resolver_that_hangs_times_out_and_the_next_answers() {
        let (hung, good) = (
            stub(|_| Says::Hang),
            stub(|q| Says::Answer(200, MEDIA, answer(q, 0, &[[203, 0, 113, 9]]))),
        );
        let begun = Instant::now();
        let got = doh(&[&hung, &good], Duration::from_secs(1)).lookup("example.com");
        assert_eq!(got, Ok(vec![Ipv4Addr::new(203, 0, 113, 9)]));
        let took = begun.elapsed();
        assert!(
            took >= Duration::from_secs(1) && took < Duration::from_secs(5),
            "{took:?}"
        );
    }

    #[test]
    fn a_literal_passes_through_and_a_name_dns_cannot_carry_is_not_found() {
        let none = Doh::with(Vec::new(), REQUEST_TIME, tls());
        assert_eq!(
            none.lookup("10.1.2.3"),
            Ok(vec![Ipv4Addr::new(10, 1, 2, 3)])
        );
        let long = format!("{}.example", "a".repeat(64));
        for name in ["", ".", "a..b", "caf\u{e9}.example", long.as_str()] {
            assert_eq!(none.lookup(name), Err(LookupError::NotFound), "{name:?}");
        }
    }

    #[test]
    fn a_query_is_id_0_with_recursion_and_one_a_question() {
        let (msg, name) = query("Example.com").unwrap();
        let mut want = vec![0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0];
        want.extend(b"\x07example\x03com\x00");
        assert_eq!(name, &want[12..]);
        want.extend([0, 1, 0, 1]);
        assert_eq!(msg, want);
    }

    #[test]
    fn a_malformed_answer_is_refused() {
        let (q, name) = query("example.com").unwrap();
        let good = answer(&q, 0, &[[192, 0, 2, 1]]);
        assert_eq!(
            reply(&name, &good),
            Ok(Found::Addrs(vec![Ipv4Addr::new(192, 0, 2, 1)]))
        );
        let mut looped = good.clone();
        // The CNAME's owner points at itself.
        let at = 12 + name.len() + 4;
        looped[at..at + 2].copy_from_slice(&[0xC0, at as u8]);
        let mut short_a = good.clone();
        short_a.truncate(good.len() - 1);
        let mut truncated = good.clone();
        truncated[2] |= 0x02;
        let mut query_back = q.clone();
        query_back[2] = 0x01;
        for (msg, why) in [
            (&good[..11], "malformed"),
            (&looped[..], "malformed"),
            (&short_a[..], "malformed"),
            (&truncated[..], "truncated"),
            (&query_back[..], "not an answer"),
        ] {
            let got = reply(&name, msg);
            assert!(matches!(&got, Err(e) if e.contains(why)), "{why}: {got:?}");
        }
    }

    #[test]
    fn a_url_must_be_https_to_an_ipv4_address_on_443() {
        assert_eq!(check_url("https://1.1.1.1/dns-query"), Ok(()));
        assert_eq!(check_url("https://8.8.8.8:443/dns-query"), Ok(()));
        for (url, why) in [
            ("https://dns.google/dns-query", "not an IPv4 address"),
            ("http://1.1.1.1/dns-query", "not https"),
            ("https://1.1.1.1:8443/dns-query", "port 8443"),
            ("https://user@1.1.1.1/dns-query", "user"),
            ("1.1.1.1", "not https"),
        ] {
            let got = check_url(url);
            assert!(matches!(&got, Err(e) if e.contains(why)), "{url}: {got:?}");
        }
    }
}
