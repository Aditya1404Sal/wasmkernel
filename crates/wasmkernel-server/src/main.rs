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
use wasmkernel_server::clock::SystemClock;
use wasmkernel_server::config::{self, Mode, Network, ServerConfig};
use wasmkernel_server::http;
use wasmkernel_server::lifetime::{self, Ticks};
use wasmkernel_server::machines::Machines;
use wasmkernel_server::remote::RemoteMachines;
use wasmkernel_server::service::Service;
use wasmkernel_server::supervisor::{self, StartError, Supervisor, WORKER_SOCKET_FD};
use wasmkernel_server::testsigner::{JWKS_FILE, KEY_FILE, Signer, TokenSpec};
use wasmkernel_server::tls::TlsListener;
use wasmkernel_server::worker::{self, WorkerArgs};

const USAGE: &str = "usage: wasmkernel-server [router | sandboxes] --config PATH
       wasmkernel-server worker --config PATH --account A --uid N --socket-fd 3
       wasmkernel-server test-signer init --dir D
       wasmkernel-server test-signer token --dir D --account A --environment E [--plan P] \
[--hosts h1,h2] [--network mirrors|open] [--ttl-secs N] [--aud X] [--iss X] [--tool X] [--sub X]
       wasmkernel-server --help | --version

With no mode, one process serves the API and runs the sandboxes. router serves the API and sends
each sandbox call to the hosts of [router.sandboxes]; sandboxes runs the sandboxes for a router,
on [sandboxes] listen, each account's in a worker process of its own, which it starts as worker
with the account's listener as fd 3.";

/// What the command line asks for.
#[derive(Debug, PartialEq, Eq)]
enum Command {
    Serve(Mode, PathBuf),
    Worker(WorkerArgs),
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
        Some(("worker", rest)) => return worker_args(rest).map(Command::Worker),
        Some(("--help" | "-h", [])) => return Ok(Command::Help),
        Some(("--version", [])) => return Ok(Command::Version),
        Some(("router", rest)) => (Mode::Router, rest),
        Some(("sandboxes", rest)) => (Mode::Sandboxes, rest),
        _ => (Mode::OneProcess, args),
    };
    let f = flags(rest, &["config"])?;
    Ok(Command::Serve(mode, PathBuf::from(need(&f, "config")?)))
}

/// A worker's flags, all four needed; its listener is fd 3 or above.
fn worker_args(args: &[String]) -> Result<WorkerArgs, CliError> {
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
    Ok(WorkerArgs {
        config: PathBuf::from(need(&f, "config")?),
        account: need(&f, "account")?.to_string(),
        uid: number("uid")?,
        socket_fd: socket_fd as i32,
    })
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

#[tokio::main]
async fn main() -> ExitCode {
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
        Ok(Command::Worker(args)) => exit_on(worker::run(args).await),
        Ok(Command::Serve(Mode::Sandboxes, path)) => exit_on(serve_sandboxes(&path).await),
        Ok(Command::Serve(mode, path)) => match serve(mode, &path).await {
            Ok(()) => ExitCode::SUCCESS,
            Err(e) => {
                eprintln!("{e}");
                ExitCode::FAILURE
            }
        },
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
    let sup = Supervisor::new(path, exe)?;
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
        ] {
            let e = parse(&args).unwrap_err();
            assert!(matches!(e, CliError::Usage(_)), "{args:?}: {e:?}");
        }
        for word in [
            "router",
            "sandboxes",
            "worker",
            "--socket-fd 3",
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
