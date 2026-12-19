// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The wasmkernel sandbox service. For now it loads the config and prints a summary.

// The service layers that use these arrive in later tasks.
#[allow(dead_code)]
mod config;
#[allow(dead_code)]
mod settings;

use std::path::PathBuf;
use std::process::ExitCode;

fn main() -> ExitCode {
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
    match config::ServerConfig::load(&path) {
        Ok(cfg) => {
            println!(
                "listen {}, kernel set {}, {} plan(s), {} account(s), {} template(s)",
                cfg.listen,
                cfg.kernel_set,
                cfg.plans.len(),
                cfg.accounts.len(),
                cfg.templates.len()
            );
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("{e}");
            ExitCode::FAILURE
        }
    }
}
