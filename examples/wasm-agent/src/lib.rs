// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! A wasm agent: opens `task-42`, runs a program, forks it into `task-42-b`, changes the
//! program in the branch, runs both at once and saves both. A second run restores both.
//! It prints the lines of the native agent; `--offline` comes in as an argument.

mod bindings {
    wit_bindgen::generate!({
        world: "agent",
        path: "wit",
        generate_all,
        async: ["export:wasi:cli/run@0.3.0#run"],
    });
}

use std::time::{Duration, Instant};

use bindings::wasi::cli::environment;
use wasmkernel_guest::{Cmd, Error, Limits, Opened, Sandbox, Who};

struct Component;

fn ms(since: Instant) -> u128 {
    since.elapsed().as_millis()
}

fn how(sb: &Sandbox) -> &'static str {
    match sb.opened() {
        Some(Opened::Fresh) => "fresh",
        Some(Opened::Restored) => "restored",
        Some(Opened::Running) => "running",
        _ => "other",
    }
}

async fn open(name: &str) -> Result<Sandbox, Error> {
    let began = Instant::now();
    let sb = Sandbox::open(name).await?;
    println!("open {name}: {} ({} ms)", how(&sb), ms(began));
    Ok(sb)
}

/// The program and the command that runs it.
fn program(offline: bool, who: &str) -> (&'static str, String, &'static str) {
    if offline {
        (
            "hello.sh",
            format!("echo hello from {who}\n"),
            "sh hello.sh",
        )
    } else {
        (
            "hello.py",
            format!("print(\"hello from {who}\")\n"),
            "python3 hello.py",
        )
    }
}

async fn save(sb: &Sandbox) -> Result<(), Error> {
    let began = Instant::now();
    let bytes = sb.save().await?;
    println!("save {}: {bytes} bytes ({} ms)", sb.name(), ms(began));
    Ok(())
}

async fn go(offline: bool) -> Result<(), Error> {
    let limits = Limits::time(Duration::from_secs(60));
    let a = open("task-42").await?;
    let (file, text_a, cmd) = program(offline, "task-42");
    let b = if how(&a) == "fresh" {
        a.write_file(file, text_a.as_bytes(), Who::User).await?;
        let out = a.run(Cmd::new(cmd), limits).await?;
        print!("task-42: {}", String::from_utf8_lossy(&out.stdout));
        let began = Instant::now();
        let b = a.fork("task-42-b").await?;
        println!("fork task-42-b: {} ms", ms(began));
        let (_, text_b, _) = program(offline, "task-42-b");
        b.write_file(file, text_b.as_bytes(), Who::User).await?;
        b
    } else {
        open("task-42-b").await?
    };
    let (out_a, out_b) = futures::join!(a.run(Cmd::new(cmd), limits), b.run(Cmd::new(cmd), limits));
    for (sb, out) in [(&a, out_a?), (&b, out_b?)] {
        print!("{}: {}", sb.name(), String::from_utf8_lossy(&out.stdout));
    }
    save(&a).await?;
    save(&b).await?;
    Ok(())
}

impl bindings::exports::wasi::cli::run::Guest for Component {
    async fn run() -> Result<(), ()> {
        let offline = environment::get_arguments()
            .iter()
            .any(|a| a == "--offline");
        go(offline).await.map_err(|e| eprintln!("wasm-agent: {e}"))
    }
}

bindings::export!(Component with_types_in bindings);
