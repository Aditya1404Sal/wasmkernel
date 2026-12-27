// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The wasmkernel sandbox service. With no mode, one process serves the HTTP API on the
//! configured address and runs the sandboxes. `router` serves the API and sends every sandbox
//! call to the `sandboxes` processes of `[router.sandboxes]`; `sandboxes` serves them the
//! internal API and runs each account's sandboxes in a `worker` process that it starts. SIGINT
//! or SIGTERM stops a process cleanly: no new request, the open ones end and store their answers,
//! then the process saves its running kept sandboxes (a router has none of its own; a
//! `sandboxes` process stops its workers, and each saves its own) and ends. `test-signer` makes
//! keys and tokens for token mode in Golem's place, for local tests.

use std::collections::BTreeMap;
use std::fmt::Debug;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::Arc;

use axum::serve::Listener;
use tokio::net::TcpListener;
use wasmkernel_server::auth::Auth;
use wasmkernel_server::b64;
use wasmkernel_server::bases::{self, BuilderArgs};
use wasmkernel_server::clock::SystemClock;
use wasmkernel_server::config::{self, Mode, Network, ServerConfig};
use wasmkernel_server::http;
use wasmkernel_server::lifetime::{self, Ticks};
use wasmkernel_server::machines::Machines;
use wasmkernel_server::profiles::ProfileKey;
use wasmkernel_server::remote::RemoteMachines;
use wasmkernel_server::service::Service;
use wasmkernel_server::supervisor::{self, StartError, Supervisor, WORKER_SOCKET_FD};
use wasmkernel_server::testsigner::{JWKS_FILE, KEY_FILE, Signer, TokenSpec};
use wasmkernel_server::tls::TlsListener;
use wasmkernel_server::worker::{self, Probe, ProbeArgs, SOCKET_KINDS, WorkerArgs};

const USAGE: &str = "usage: wasmkernel-server [router | sandboxes] --config PATH
       wasmkernel-server worker --config PATH --account A --uid N --socket-fd 3
       wasmkernel-server worker --probe WHAT --uid N --config PATH
       wasmkernel-server builder --config PATH --profile KEY --out DIR
       wasmkernel-server builder --probe WHAT --uid N --config PATH --out DIR
       wasmkernel-server test-signer init --dir D
       wasmkernel-server test-signer token --dir D --account A --environment E [--plan P] \
[--hosts h1,h2] [--network mirrors|open] [--ttl-secs N] [--aud X] [--iss X] [--tool X] [--sub X]
       wasmkernel-server --help | --version

With no mode, one process serves the API and runs the sandboxes. router serves the API and sends
each sandbox call to the hosts of [router.sandboxes]; sandboxes runs the sandboxes for a router,
on [sandboxes] listen, each account's in a worker process of its own, which it starts as worker
with the account's listener as fd 3. It starts builder to build the base of a profile (KEY: the
base64 of its canonical text) in DIR. worker --probe, as uid 0, runs as uid N, confines itself as
a worker and tries WHAT: read PATH, write PATH, connect HOST:PORT, ptrace, unshare, clone-newuser
(a raw clone into a new user namespace), clone3, cache (load the shared kernel cache), maps (read
vm.max_map_count), resolve NAME (look a name up as a sandbox does, over [sandboxes] doh if set),
socket KIND or socketpair KIND (KIND: unix, inet, inet6, netlink-route, netlink-diag, vsock,
packet or alg) or addresses (count the host's IPv4 addresses, as a sandbox's network does); it
prints ok, errno N or what failed. builder --probe confines as a builder of DIR instead.";

/// What the command line asks for.
#[derive(Debug, PartialEq, Eq)]
enum Command {
    Serve(Mode, PathBuf),
    Worker(WorkerArgs),
    Probe(ProbeArgs),
    Builder(BuilderArgs),
    TestSigner(Vec<String>),
    Help,
    Version,
}

fn version() -> String {
    format!("wasmkernel-server {}", env!("CARGO_PKG_VERSION"))
}

fn command(args: &[String]) -> Result<Command, CliError> {
    let (mode, rest) = match args.split_first().map(|(a, rest)| (a.as_str(), rest)) {
        Some(("test-signer", rest)) => return Ok(Command::TestSigner(rest.to_vec())),
        Some(("worker", rest)) => return worker_args(rest),
        Some(("builder", rest)) => return builder_args(rest),
        Some(("--help" | "-h", [])) => return Ok(Command::Help),
        Some(("--version", [])) => return Ok(Command::Version),
        Some(("router", rest)) => (Mode::Router, rest),
        Some(("sandboxes", rest)) => (Mode::Sandboxes, rest),
        _ => (Mode::OneProcess, args),
    };
    let f = flags(rest, &["config"])?;
    Ok(Command::Serve(mode, PathBuf::from(need(&f, "config")?)))
}

/// A worker's flags, all four needed; its listener is fd 3 or above. With `--probe`, a probe's.
fn worker_args(args: &[String]) -> Result<Command, CliError> {
    if let Some(at) = args.iter().position(|a| a == "--probe") {
        return probe_args(args, at, false);
    }
    let f = flags(args, &["config", "account", "uid", "socket-fd"])?;
    let number = |name: &str| {
        let text = need(&f, name)?;
        text.parse::<u32>()
            .map_err(|_| usage(format!("--{name} {text}: not a number")))
    };
    let socket_fd = number("socket-fd")?;
    if socket_fd < WORKER_SOCKET_FD as u32 {
        return Err(usage(format!(
            "--socket-fd {socket_fd}: use {WORKER_SOCKET_FD} or above; 0 to 2 are the standard \
             streams"
        )));
    }
    Ok(Command::Worker(WorkerArgs {
        config: PathBuf::from(need(&f, "config")?),
        account: need(&f, "account")?.to_string(),
        uid: number("uid")?,
        socket_fd: socket_fd as i32,
    }))
}

/// A probe's flags, with `--probe WHAT` at `at`: `--config` and `--uid`, and a builder's `--out`.
fn probe_args(args: &[String], at: usize, builder: bool) -> Result<Command, CliError> {
    let (probe, words) = probe_of(&args[at + 1..])?;
    let rest: Vec<String> = args[..at]
        .iter()
        .chain(&args[at + 1 + words..])
        .cloned()
        .collect();
    let names: &[&str] = if builder {
        &["config", "uid", "out"]
    } else {
        &["config", "uid"]
    };
    let f = flags(&rest, names)?;
    let uid = need(&f, "uid")?;
    let uid = uid
        .parse()
        .map_err(|_| usage(format!("--uid {uid}: not a number")))?;
    let out = match builder {
        true => Some(PathBuf::from(need(&f, "out")?)),
        false => None,
    };
    Ok(Command::Probe(ProbeArgs {
        config: PathBuf::from(need(&f, "config")?),
        uid,
        probe,
        out,
    }))
}

/// The probe at the start of `words`, and how many words it took.
fn probe_of(words: &[String]) -> Result<(Probe, usize), CliError> {
    let arg = |what: &str| {
        words
            .get(1)
            .cloned()
            .ok_or_else(|| usage(format!("--probe {what} needs its argument")))
    };
    match words.first().map(String::as_str) {
        Some("read") => Ok((Probe::Read(arg("read")?.into()), 2)),
        Some("write") => Ok((Probe::Write(arg("write")?.into()), 2)),
        Some("connect") => Ok((Probe::Connect(arg("connect")?), 2)),
        Some("ptrace") => Ok((Probe::Ptrace, 1)),
        Some("unshare") => Ok((Probe::Unshare, 1)),
        Some("clone-newuser") => Ok((Probe::CloneNewUser, 1)),
        Some("clone3") => Ok((Probe::Clone3, 1)),
        Some("cache") => Ok((Probe::Cache, 1)),
        Some("maps") => Ok((Probe::Maps, 1)),
        Some("resolve") => Ok((Probe::Resolve(arg("resolve")?), 2)),
        Some(what @ ("socket" | "socketpair")) => {
            let kind = arg(what)?;
            if !SOCKET_KINDS.contains(&kind.as_str()) {
                return Err(usage(format!(
                    "--probe {what} {kind}: use one of {}",
                    SOCKET_KINDS.join(", ")
                )));
            }
            match what {
                "socket" => Ok((Probe::Socket(kind), 2)),
                _ => Ok((Probe::SocketPair(kind), 2)),
            }
        }
        Some("addresses") => Ok((Probe::Addresses, 1)),
        Some(other) => Err(usage(format!(
            "--probe {other}: use read PATH, write PATH, connect HOST:PORT, ptrace, unshare, \
             clone-newuser, clone3, cache, maps, resolve NAME, socket KIND, socketpair KIND or \
             addresses"
        ))),
        None => Err(usage("--probe needs what to try".into())),
    }
}

/// A builder's flags, all three needed; `--profile` is the base64 of a canonical profile key.
/// With `--probe`, a builder's probe.
fn builder_args(args: &[String]) -> Result<Command, CliError> {
    if let Some(at) = args.iter().position(|a| a == "--probe") {
        return probe_args(args, at, true);
    }
    let f = flags(args, &["config", "profile", "out"])?;
    let text = need(&f, "profile")?;
    let key = b64::decode(text)
        .and_then(|bytes| String::from_utf8(bytes).ok())
        .and_then(|canonical| ProfileKey::from_canonical(&canonical))
        .ok_or_else(|| usage(format!("--profile {text}: not the base64 of a profile key")))?;
    Ok(Command::Builder(BuilderArgs {
        config: PathBuf::from(need(&f, "config")?),
        profile: key,
        out: PathBuf::from(need(&f, "out")?),
    }))
}

fn exit_on(started: Result<(), StartError>) -> ExitCode {
    match started {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("{e}");
            ExitCode::from(e.exit_code())
        }
    }
}

/// No runtime yet: a worker, a probe and a builder confine themselves before any thread starts.
fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match command(&args) {
        Ok(Command::Help) => {
            println!("{USAGE}");
            ExitCode::SUCCESS
        }
        Ok(Command::Version) => {
            println!("{}", version());
            ExitCode::SUCCESS
        }
        Ok(Command::TestSigner(rest)) => match test_signer(&rest) {
            Ok(out) => {
                println!("{out}");
                ExitCode::SUCCESS
            }
            Err(CliError::Usage(e)) => {
                eprintln!("{e}\n{USAGE}");
                ExitCode::from(2)
            }
            Err(CliError::Failed(e)) => {
                eprintln!("{e}");
                ExitCode::FAILURE
            }
        },
        Ok(Command::Worker(args)) => exit_on(worker::main(args)),
        Ok(Command::Probe(args)) => exit_on(worker::probe(&args).map(|line| println!("{line}"))),
        Ok(Command::Builder(args)) => ExitCode::from(bases::builder(&args)),
        Ok(Command::Serve(mode, path)) => {
            let rt = tokio::runtime::Builder::new_multi_thread()
                .enable_all()
                .build();
            let rt = match rt {
                Ok(rt) => rt,
                Err(e) => {
                    eprintln!("no runtime: {e}");
                    return ExitCode::FAILURE;
                }
            };
            match mode {
                Mode::Sandboxes => exit_on(rt.block_on(serve_sandboxes(&path))),
                mode => match rt.block_on(serve(mode, &path)) {
                    Ok(()) => ExitCode::SUCCESS,
                    Err(e) => {
                        eprintln!("{e}");
                        ExitCode::FAILURE
                    }
                },
            }
        }
        Err(CliError::Usage(e) | CliError::Failed(e)) => {
            eprintln!("{e}\n{USAGE}");
            ExitCode::from(2)
        }
    }
}

async fn bind(listen: &str) -> Result<TcpListener, String> {
    TcpListener::bind(listen)
        .await
        .map_err(|e| format!("cannot listen on {listen}: {e}"))
}

/// One process of `mode` on the config in `path`, until a signal stops it.
async fn serve(mode: Mode, path: &Path) -> Result<(), String> {
    let cfg = ServerConfig::load_for(path, mode).map_err(|e| e.to_string())?;
    let auth = Arc::new(Auth::new(&cfg).map_err(|e| e.to_string())?);
    if let Some(warning) = cfg.keys_beside_tokens() {
        eprintln!("{warning}");
    }
    let mut ready = format!(
        "listening on {}, kernel set {}, {} plan(s), {} account(s)",
        cfg.listen,
        cfg.kernel_set,
        cfg.plans.len(),
        cfg.accounts.len()
    );
    let tcp = bind(&cfg.listen).await?;
    let Some(router) = cfg.router.clone().filter(|_| mode == Mode::Router) else {
        let started = tokio::task::spawn_blocking(|| Service::start(cfg, Arc::new(SystemClock)));
        let service = started
            .await
            .map_err(|e| format!("the service did not start: {e}"))?;
        return serve_api(tcp, Arc::new(service), auth, ready).await;
    };
    let secret = config::read_secret(&router.internal_secret_file).map_err(|e| e.to_string())?;
    let hosts = router.sandboxes.len();
    let remote: Arc<dyn Machines> = Arc::new(RemoteMachines::new(router.sandboxes, secret));
    // A router start leaves the hosts' temporary sandboxes: their processes may still run.
    let started = tokio::task::spawn_blocking(move || {
        Service::start_with(cfg, Arc::new(SystemClock), remote, false)
    });
    let service = started
        .await
        .map_err(|e| format!("the service did not start: {e}"))?;
    ready.push_str(&format!(", router of {hosts} sandbox host(s)"));
    match router.tls {
        None => serve_api(tcp, Arc::new(service), auth, ready).await,
        Some((cert, key)) => {
            let tls = TlsListener::new(tcp, &cert, &key)?;
            serve_api(tls, Arc::new(service), auth, format!("{ready}, over HTTPS")).await
        }
    }
}

/// The API on `listener` with its sweep and usage ticks, then the service's shutdown.
async fn serve_api<L>(
    listener: L,
    service: Arc<Service>,
    auth: Arc<Auth>,
    ready: String,
) -> Result<(), String>
where
    L: Listener,
    L::Addr: Debug,
{
    let ticks = Ticks::start(service.clone()).map_err(|e| format!("no sweep thread: {e}"))?;
    println!("{ready}");
    let served = http::serve(listener, service.clone(), auth, signalled()).await;
    // Every answer is stored: the sandboxes can go, off the async threads.
    let down = tokio::task::spawn_blocking(move || {
        ticks.stop();
        service.shutdown();
    });
    let down = down.await;
    served.map_err(|e| e.to_string())?;
    down.map_err(|e| format!("the shutdown failed: {e}"))
}

/// The supervisor of a pod's workers, serving the internal API to a router.
async fn serve_sandboxes(path: &Path) -> Result<(), StartError> {
    let exe = std::env::current_exe()
        .map_err(|e| StartError::Failed(format!("cannot find this program's file: {e}")))?;
    let path = path.to_path_buf();
    // The kernel compiles before the start: off the async threads.
    let sup = tokio::task::spawn_blocking(move || Supervisor::new(&path, exe))
        .await
        .map_err(|e| StartError::Failed(format!("the supervisor did not start: {e}")))??;
    let cfg = sup.config();
    let tcp = bind(&cfg.listen).await.map_err(StartError::Failed)?;
    let first = cfg.sandboxes.as_ref().map_or(0, |s| s.first_uid);
    println!(
        "listening on {} for a router, kernel set {}, {} plan(s), workers from uid {first}",
        cfg.listen,
        cfg.kernel_set,
        cfg.plans.len()
    );
    supervisor::serve(tcp, sup, signalled())
        .await
        .map_err(|e| StartError::Failed(e.to_string()))
}

/// The first SIGINT or SIGTERM.
async fn signalled() {
    lifetime::stop_signal().await;
    eprintln!("wasmkernel-server: stopping");
}

#[derive(Debug, PartialEq, Eq)]
enum CliError {
    Usage(String),
    Failed(String),
}

fn usage(why: String) -> CliError {
    CliError::Usage(why)
}

/// `--name value` pairs, each name in `allowed` and given once.
fn flags<'a>(args: &'a [String], allowed: &[&str]) -> Result<BTreeMap<&'a str, &'a str>, CliError> {
    let mut found = BTreeMap::new();
    let mut args = args.iter();
    while let Some(arg) = args.next() {
        let name = arg
            .strip_prefix("--")
            .filter(|name| allowed.contains(name))
            .ok_or_else(|| usage(format!("unknown argument {arg}")))?;
        let value = args
            .next()
            .ok_or_else(|| usage(format!("--{name} needs a value")))?;
        if found.insert(name, value.as_str()).is_some() {
            return Err(usage(format!("--{name} is given twice")));
        }
    }
    Ok(found)
}

fn need<'a>(flags: &BTreeMap<&str, &'a str>, name: &str) -> Result<&'a str, CliError> {
    flags
        .get(name)
        .copied()
        .ok_or_else(|| usage(format!("--{name} is needed")))
}

/// `init` writes a new signer's key and JWKS; `token` prints a token of the saved signer.
fn test_signer(args: &[String]) -> Result<String, CliError> {
    let Some((command, rest)) = args.split_first() else {
        return Err(usage("test-signer needs init or token".into()));
    };
    match command.as_str() {
        "init" => {
            let f = flags(rest, &["dir"])?;
            let dir = Path::new(need(&f, "dir")?);
            let signer = Signer::generate();
            signer.save(dir).map_err(|e| {
                CliError::Failed(format!("cannot save a signer in {}: {e}", dir.display()))
            })?;
            Ok(format!(
                "wrote {} and {} (kid {})",
                dir.join(KEY_FILE).display(),
                dir.join(JWKS_FILE).display(),
                signer.kid()
            ))
        }
        "token" => {
            let allowed = [
                "dir",
                "account",
                "environment",
                "plan",
                "hosts",
                "network",
                "ttl-secs",
                "aud",
                "iss",
                "tool",
                "sub",
            ];
            let f = flags(rest, &allowed)?;
            let dir = Path::new(need(&f, "dir")?);
            let mut spec = TokenSpec {
                account: need(&f, "account")?.into(),
                environment: need(&f, "environment")?.into(),
                ..Default::default()
            };
            if let Some(plan) = f.get("plan") {
                spec.plan = Some(plan.to_string());
            }
            if let Some(hosts) = f.get("hosts") {
                let hosts = hosts.split(',').filter(|h| !h.is_empty());
                spec.hosts = hosts.map(str::to_string).collect();
            }
            if let Some(network) = f.get("network") {
                spec.network = Some(match *network {
                    "mirrors" => Network::Mirrors,
                    "open" => Network::Open,
                    other => return Err(usage(format!("--network {other}: use mirrors or open"))),
                });
            }
            if let Some(ttl) = f.get("ttl-secs") {
                let ttl: u64 = ttl
                    .parse()
                    .map_err(|_| usage(format!("--ttl-secs {ttl}: not a number of seconds")))?;
                spec.exp = spec.iat.saturating_add(ttl);
            }
            for (name, claim) in [
                ("aud", &mut spec.aud),
                ("iss", &mut spec.iss),
                ("sub", &mut spec.sub),
            ] {
                if let Some(value) = f.get(name) {
                    *claim = value.to_string();
                }
            }
            if let Some(tool) = f.get("tool") {
                spec.tool = Some(tool.to_string());
            }
            let signer = Signer::load(dir).map_err(|e| {
                CliError::Failed(format!("cannot load the signer in {}: {e}", dir.display()))
            })?;
            Ok(signer.token(&spec))
        }
        other => Err(usage(format!("unknown test-signer command {other}"))),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::SystemTime;
    use wasmkernel_server::config::{JwksSource, TokensConfig};
    use wasmkernel_server::profiles::CpuEngine;
    use wasmkernel_server::token::TokenVerifier;

    fn run(args: &[&str]) -> Result<String, CliError> {
        let args: Vec<String> = args.iter().map(|a| a.to_string()).collect();
        test_signer(&args)
    }

    #[test]
    fn init_then_token_gives_a_token_the_server_takes() {
        let dir = std::env::temp_dir().join(format!("wks-cli-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let d = dir.to_str().unwrap();
        let out = run(&["init", "--dir", d]).unwrap();
        assert!(
            out.starts_with(&format!("wrote {d}/signer.pk8 and {d}/jwks.json (kid ")),
            "{out}"
        );
        let again = run(&["init", "--dir", d]).unwrap_err();
        assert!(
            matches!(&again, CliError::Failed(e) if e.contains("exists")),
            "{again:?}"
        );

        let token = run(&[
            "token",
            "--dir",
            d,
            "--account",
            "acct-1",
            "--environment",
            "env-1",
            "--plan",
            "dev",
            "--hosts",
            "a.example,b.example",
            "--network",
            "open",
            "--ttl-secs",
            "120",
        ])
        .unwrap();
        let v = TokenVerifier::new(&TokensConfig {
            issuer: "golem-local".into(),
            audience: "compute".into(),
            jwks: JwksSource::File(dir.join("jwks.json")),
            admin_subject: "service:registry".into(),
        })
        .unwrap();
        let c = v.verify(&token, SystemTime::now()).unwrap();
        assert_eq!(
            (c.account.as_str(), c.environment.as_str()),
            ("acct-1", "env-1")
        );
        assert_eq!(c.plan.as_deref(), Some("dev"));
        assert_eq!(c.hosts, ["a.example", "b.example"]);
        assert_eq!(c.network, Some(Network::Open));
        assert_eq!(c.exp - c.iat, 120);
        assert_eq!(
            (c.sub.as_str(), c.tool.as_deref()),
            ("agent:test", Some("compute"))
        );

        let admin = run(&[
            "token",
            "--dir",
            d,
            "--account",
            "acct-1",
            "--environment",
            "env-1",
            "--sub",
            "service:registry",
            "--aud",
            "other",
            "--iss",
            "elsewhere",
            "--tool",
            "bash",
        ])
        .unwrap();
        let c = v.verify(&admin, SystemTime::now());
        assert_eq!(c, Err(wasmkernel_server::token::TokenError::WrongIssuer));
        let _ = std::fs::remove_dir_all(&dir);
    }

    fn parse(args: &[&str]) -> Result<Command, CliError> {
        let args: Vec<String> = args.iter().map(|a| a.to_string()).collect();
        command(&args)
    }

    #[test]
    fn each_mode_and_flag_is_a_command() {
        let serve = |mode, path: &str| Ok(Command::Serve(mode, PathBuf::from(path)));
        assert_eq!(
            parse(&["--config", "c.toml"]),
            serve(Mode::OneProcess, "c.toml")
        );
        assert_eq!(
            parse(&["router", "--config", "r.toml"]),
            serve(Mode::Router, "r.toml")
        );
        let sandboxes = parse(&["sandboxes", "--config", "s.toml"]);
        assert_eq!(sandboxes, serve(Mode::Sandboxes, "s.toml"));
        assert_eq!(parse(&["--help"]), Ok(Command::Help));
        assert_eq!(parse(&["--version"]), Ok(Command::Version));
        assert_eq!(
            version(),
            format!("wasmkernel-server {}", env!("CARGO_PKG_VERSION"))
        );
        let worker = parse(&[
            "worker",
            "--config",
            "s.toml",
            "--account",
            "--uid",
            "--uid",
            "10000",
            "--socket-fd",
            "3",
        ]);
        let args = WorkerArgs {
            config: PathBuf::from("s.toml"),
            account: "--uid".into(),
            uid: 10_000,
            socket_fd: 3,
        };
        assert_eq!(worker, Ok(Command::Worker(args)));
        let probe = |words: &[&str], probe| {
            let mut args = vec!["worker", "--probe"];
            args.extend_from_slice(words);
            args.extend_from_slice(&["--uid", "59999", "--config", "s.toml"]);
            let want = ProbeArgs {
                config: PathBuf::from("s.toml"),
                uid: 59_999,
                probe,
                out: None,
            };
            assert_eq!(parse(&args), Ok(Command::Probe(want)), "{words:?}");
        };
        probe(&["read", "/a b"], Probe::Read("/a b".into()));
        probe(&["write", "/w"], Probe::Write("/w".into()));
        probe(
            &["connect", "1.2.3.4:443"],
            Probe::Connect("1.2.3.4:443".into()),
        );
        probe(&["ptrace"], Probe::Ptrace);
        probe(&["unshare"], Probe::Unshare);
        probe(&["clone-newuser"], Probe::CloneNewUser);
        probe(&["clone3"], Probe::Clone3);
        probe(&["cache"], Probe::Cache);
        probe(&["maps"], Probe::Maps);
        probe(
            &["resolve", "example.com"],
            Probe::Resolve("example.com".into()),
        );
        probe(&["socket", "vsock"], Probe::Socket("vsock".into()));
        probe(&["socketpair", "unix"], Probe::SocketPair("unix".into()));
        probe(&["addresses"], Probe::Addresses);
        let reordered = parse(&[
            "worker", "--config", "s.toml", "--uid", "7", "--probe", "maps",
        ]);
        assert!(matches!(reordered, Ok(Command::Probe(p)) if p.uid == 7 && p.probe == Probe::Maps));
        let built = parse(&[
            "builder", "--probe", "write", "/w", "--uid", "9999", "--config", "s.toml", "--out",
            "o",
        ]);
        let want = ProbeArgs {
            config: PathBuf::from("s.toml"),
            uid: 9_999,
            probe: Probe::Write("/w".into()),
            out: Some(PathBuf::from("o")),
        };
        assert_eq!(built, Ok(Command::Probe(want)));
        let key = ProfileKey {
            template: "python".into(),
            cpus: 2,
            memory_mib: 512,
            disk_mib: 1024,
            kernel_set: "d972500-d7.1".into(),
            cpu_engine: CpuEngine::Default,
        };
        let profile = b64::encode(key.canonical().as_bytes());
        let builder = [
            "builder",
            "--config",
            "s.toml",
            "--profile",
            &profile,
            "--out",
            "o",
        ];
        let not_a_key = b64::encode(b"template python\n");
        let args = BuilderArgs {
            config: PathBuf::from("s.toml"),
            profile: key,
            out: PathBuf::from("o"),
        };
        assert_eq!(parse(&builder), Ok(Command::Builder(args)));
        let signer = parse(&["test-signer", "init", "--dir", "d"]);
        assert_eq!(
            signer,
            Ok(Command::TestSigner(vec![
                "init".into(),
                "--dir".into(),
                "d".into()
            ]))
        );
        for args in [
            vec![],
            vec!["--config"],
            vec!["router"],
            vec!["router", "--config", "a", "--config", "b"],
            vec!["--bogus", "x"],
            vec!["--help", "--config", "c"],
            vec!["serve", "--config", "c"],
            vec!["worker", "--config", "c", "--account", "a", "--uid", "1"],
            vec![
                "worker",
                "--config",
                "c",
                "--account",
                "a",
                "--uid",
                "x",
                "--socket-fd",
                "3",
            ],
            vec![
                "worker",
                "--config",
                "c",
                "--account",
                "a",
                "--uid",
                "1",
                "--socket-fd",
                "0",
            ],
            vec!["worker", "--probe", "fly", "--uid", "1", "--config", "c"],
            vec!["worker", "--probe", "read", "--uid", "1", "--config", "c"],
            vec![
                "worker", "--probe", "socket", "tipc", "--uid", "1", "--config", "c",
            ],
            vec!["worker", "--probe", "ptrace", "--config", "c"],
            vec![
                "worker",
                "--probe",
                "maps",
                "--uid",
                "1",
                "--config",
                "c",
                "--account",
                "a",
            ],
            vec!["worker", "--probe"],
            vec![
                "worker", "--probe", "maps", "--uid", "1", "--config", "c", "--out", "o",
            ],
            vec!["builder", "--probe", "maps", "--uid", "1", "--config", "c"],
            vec!["builder", "--config", "c", "--profile", &profile],
            vec!["builder", "--config", "c", "--profile", "%%", "--out", "o"],
            vec![
                "builder",
                "--config",
                "c",
                "--profile",
                &not_a_key,
                "--out",
                "o",
            ],
        ] {
            let e = parse(&args).unwrap_err();
            assert!(matches!(e, CliError::Usage(_)), "{args:?}: {e:?}");
        }
        for word in [
            "router",
            "sandboxes",
            "worker",
            "--socket-fd 3",
            "--probe",
            "builder",
            "--profile",
            "test-signer",
            "--help",
            "--version",
        ] {
            assert!(USAGE.contains(word), "{word}");
        }
    }

    #[test]
    fn bad_arguments_are_usage_errors() {
        for args in [
            vec![],
            vec!["sign"],
            vec!["init"],
            vec!["init", "--dir"],
            vec!["init", "--dir", "/a", "--dir", "/b"],
            vec!["init", "--dir", "/a", "--account", "x"],
            vec!["token", "--dir", "/a", "--account", "x"],
            vec![
                "token",
                "--dir",
                "/a",
                "--account",
                "x",
                "--environment",
                "y",
                "--network",
                "all",
            ],
            vec![
                "token",
                "--dir",
                "/a",
                "--account",
                "x",
                "--environment",
                "y",
                "--ttl-secs",
                "-1",
            ],
        ] {
            let e = run(&args).unwrap_err();
            assert!(matches!(e, CliError::Usage(_)), "{args:?}: {e:?}");
        }
    }
}
