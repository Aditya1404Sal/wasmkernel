// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The wasmkernel sandbox service: the HTTP API on the configured address.

use std::path::PathBuf;
use std::process::ExitCode;
use std::sync::Arc;

use wasmkernel_server::clock::SystemClock;
use wasmkernel_server::config::ServerConfig;
use wasmkernel_server::http;
use wasmkernel_server::service::Service;

#[tokio::main]
async fn main() -> ExitCode {
    let mut args = std::env::args().skip(1);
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
        eprintln!("usage: wasmkernel-server --config PATH");
        return ExitCode::from(2);
    };
    let cfg = match ServerConfig::load(&path) {
        Ok(cfg) => cfg,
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
    println!(
        "listening on {}, kernel set {}, {} plan(s), {} account(s)",
        cfg.listen,
        cfg.kernel_set,
        cfg.plans.len(),
        cfg.accounts.len()
    );
    let app = http::router(Arc::new(Service::new(cfg, Arc::new(SystemClock))));
    match axum::serve(listener, app).await {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("{e}");
            ExitCode::FAILURE
        }
    }
}
