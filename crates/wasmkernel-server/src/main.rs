// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The wasmkernel sandbox service: the HTTP API on the configured address. SIGINT or SIGTERM
//! stops it cleanly: no new request, the open ones end and store their answers, the kept
//! sandboxes are saved, then the process ends.

use std::path::PathBuf;
use std::process::ExitCode;
use std::sync::Arc;

use tokio::signal::unix::{SignalKind, signal};
use wasmkernel_server::clock::SystemClock;
use wasmkernel_server::config::ServerConfig;
use wasmkernel_server::http;
use wasmkernel_server::lifetime::Ticks;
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
    let served = http::serve(listener, service.clone(), signalled()).await;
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
