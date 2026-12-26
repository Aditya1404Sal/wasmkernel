// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The wasmkernel sandbox service: the HTTP API on the configured address. SIGINT or SIGTERM
//! stops it cleanly: no new request, the open ones end and store their answers, the kept
//! sandboxes are saved, then the process ends. `test-signer` makes keys and tokens for token
//! mode in Golem's place, for local tests.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::Arc;

use tokio::signal::unix::{SignalKind, signal};
use wasmkernel_server::auth::Auth;
use wasmkernel_server::clock::SystemClock;
use wasmkernel_server::config::{Network, ServerConfig};
use wasmkernel_server::http;
use wasmkernel_server::lifetime::Ticks;
use wasmkernel_server::service::Service;
use wasmkernel_server::testsigner::{JWKS_FILE, KEY_FILE, Signer, TokenSpec};

const USAGE: &str = "usage: wasmkernel-server --config PATH
       wasmkernel-server test-signer init --dir D
       wasmkernel-server test-signer token --dir D --account A --environment E [--plan P] \
[--hosts h1,h2] [--network mirrors|open] [--ttl-secs N] [--aud X] [--iss X] [--tool X] [--sub X]";

#[tokio::main]
async fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if let Some(("test-signer", rest)) = args.split_first().map(|(a, rest)| (a.as_str(), rest)) {
        return match test_signer(rest) {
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
        };
    }
    let mut args = args.into_iter();
    let mut path: Option<PathBuf> = None;
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--config" => path = args.next().map(PathBuf::from),
            other => {
                eprintln!("unknown argument {other}");
                return ExitCode::from(2);
            }
        }
    }
    let Some(path) = path else {
        eprintln!("{USAGE}");
        return ExitCode::from(2);
    };
    let cfg = match ServerConfig::load(&path) {
        Ok(cfg) => cfg,
        Err(e) => {
            eprintln!("{e}");
            return ExitCode::FAILURE;
        }
    };
    let auth = match Auth::new(&cfg) {
        Ok(auth) => Arc::new(auth),
        Err(e) => {
            eprintln!("{e}");
            return ExitCode::FAILURE;
        }
    };
    let listener = match tokio::net::TcpListener::bind(&cfg.listen).await {
        Ok(l) => l,
        Err(e) => {
            eprintln!("cannot listen on {}: {e}", cfg.listen);
            return ExitCode::FAILURE;
        }
    };
    let ready = format!(
        "listening on {}, kernel set {}, {} plan(s), {} account(s)",
        cfg.listen,
        cfg.kernel_set,
        cfg.plans.len(),
        cfg.accounts.len()
    );
    let started = tokio::task::spawn_blocking(|| Service::start(cfg, Arc::new(SystemClock)));
    let service = match started.await {
        Ok(service) => Arc::new(service),
        Err(e) => {
            eprintln!("the service did not start: {e}");
            return ExitCode::FAILURE;
        }
    };
    let ticks = match Ticks::start(service.clone()) {
        Ok(ticks) => ticks,
        Err(e) => {
            eprintln!("no sweep thread: {e}");
            return ExitCode::FAILURE;
        }
    };
    println!("{ready}");
    let served = http::serve(listener, service.clone(), auth, signalled()).await;
    // Every answer is stored: the sandboxes can go, off the async threads.
    let down = tokio::task::spawn_blocking(move || {
        ticks.stop();
        service.shutdown();
    });
    let down = down.await;
    match (served, down) {
        (Ok(()), Ok(())) => ExitCode::SUCCESS,
        (Err(e), _) => {
            eprintln!("{e}");
            ExitCode::FAILURE
        }
        (_, Err(e)) => {
            eprintln!("the shutdown failed: {e}");
            ExitCode::FAILURE
        }
    }
}

/// The first SIGINT or SIGTERM.
async fn signalled() {
    let interrupted = async {
        if tokio::signal::ctrl_c().await.is_err() {
            std::future::pending::<()>().await;
        }
    };
    match signal(SignalKind::terminate()) {
        Ok(mut terminated) => tokio::select! {
            () = interrupted => {}
            _ = terminated.recv() => {}
        },
        Err(e) => {
            eprintln!("no SIGTERM handler ({e}): only SIGINT stops the server");
            interrupted.await;
        }
    }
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
