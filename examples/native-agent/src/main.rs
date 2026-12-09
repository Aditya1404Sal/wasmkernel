// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! A native agent: opens `task-42`, runs a program, forks it into `task-42-b`, changes the
//! program in the branch, runs both at once and saves both. A second run restores both.

use std::path::PathBuf;
use std::process::ExitCode;
use std::thread;
use std::time::{Duration, Instant};

use wasmkernel_sandbox::{
    Cmd, Config, Download, Egress, Error, KernelSet, Kernels, Limits, Opened, Sandbox, Sandboxes,
    Who,
};

const USAGE: &str = "usage: native-agent (--set DIR | --download URL) [--cpus N] [--offline] \
                     --save-dir DIR --cache-dir DIR";

struct Args {
    kernels: Kernels,
    cpus: u32,
    offline: bool,
    save_dir: PathBuf,
    cache_dir: PathBuf,
}

fn parse() -> Result<Args, String> {
    let mut set = None;
    let mut url = None;
    let (mut cpus, mut offline) = (2, false);
    let (mut save_dir, mut cache_dir) = (None, None);
    let mut it = std::env::args().skip(1);
    while let Some(flag) = it.next() {
        let mut value = || it.next().ok_or(format!("{flag} needs a value"));
        match flag.as_str() {
            "--set" => set = Some(PathBuf::from(value()?)),
            "--download" => url = Some(value()?),
            "--cpus" => cpus = value()?.parse().map_err(|_| "--cpus is not a number")?,
            "--offline" => offline = true,
            "--save-dir" => save_dir = Some(PathBuf::from(value()?)),
            "--cache-dir" => cache_dir = Some(PathBuf::from(value()?)),
            other => return Err(format!("unknown flag {other}")),
        }
    }
    let save_dir = save_dir.ok_or("--save-dir is required")?;
    let cache_dir = cache_dir.ok_or("--cache-dir is required")?;
    let kernels = match (set, url) {
        (Some(dir), None) => Kernels::Set(KernelSet::from_dir(dir).map_err(|e| e.to_string())?),
        (None, Some(url)) => {
            Kernels::Download(Download::pinned().url(url).cache_dir(cache_dir.clone()))
        }
        _ => return Err("give exactly one of --set and --download".into()),
    };
    Ok(Args {
        kernels,
        cpus,
        offline,
        save_dir,
        cache_dir,
    })
}

fn ms(since: Instant) -> u128 {
    since.elapsed().as_millis()
}

fn how(sb: &Sandbox) -> &'static str {
    // The one place that reads the open result.
    match sb.opened() {
        Some(Opened::Fresh) => "fresh",
        Some(Opened::Restored) => "restored",
        Some(Opened::Running) => "running",
        Some(Opened::Forked) => "forked",
        _ => "other",
    }
}

fn open(sbs: &Sandboxes, name: &str) -> Result<Sandbox, Error> {
    let began = Instant::now();
    let sb = sbs.open(name)?;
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

fn run_both(a: &Sandbox, b: &Sandbox, cmd: &str) -> Result<(), Error> {
    let limits = Limits::time(Duration::from_secs(60));
    let outs = thread::scope(|s| {
        let runs = [a, b].map(|sb| s.spawn(move || sb.run(Cmd::new(cmd), limits)));
        runs.map(|h| h.join().expect("a run thread panicked"))
    });
    for (sb, out) in [a, b].into_iter().zip(outs) {
        let out = out?;
        print!("{}: {}", sb.name(), String::from_utf8_lossy(&out.stdout));
    }
    Ok(())
}

fn save(sb: &Sandbox) -> Result<(), Error> {
    let began = Instant::now();
    let bytes = sb.save()?;
    println!("save {}: {bytes} bytes ({} ms)", sb.name(), ms(began));
    Ok(())
}

fn go(args: Args) -> Result<(), Error> {
    let (prepare, egress) = if args.offline {
        (String::new(), Egress::None)
    } else {
        (
            "/etc/kw-apk-enable && apk add python3".to_string(),
            Egress::allow_hosts(["dl-cdn.alpinelinux.org"]),
        )
    };
    let sbs = Sandboxes::new(Config {
        kernels: args.kernels,
        cpus: args.cpus,
        prepare,
        save_dir: Some(args.save_dir),
        cache_dir: Some(args.cache_dir),
        egress,
        ..Config::default()
    })?;
    let a = open(&sbs, "task-42")?;
    let (file, text_a, cmd) = program(args.offline, "task-42");
    let b = if how(&a) == "fresh" {
        a.write_file(file, text_a.as_bytes(), Who::User)?;
        let out = a.run(Cmd::new(cmd), Limits::time(Duration::from_secs(60)))?;
        print!("task-42: {}", String::from_utf8_lossy(&out.stdout));
        let began = Instant::now();
        let b = a.fork("task-42-b")?;
        println!("fork task-42-b: {} ms", ms(began));
        let (_, text_b, _) = program(args.offline, "task-42-b");
        b.write_file(file, text_b.as_bytes(), Who::User)?;
        b
    } else {
        open(&sbs, "task-42-b")?
    };
    run_both(&a, &b, cmd)?;
    save(&a)?;
    save(&b)?;
    sbs.shutdown();
    Ok(())
}

fn main() -> ExitCode {
    let args = match parse() {
        Ok(a) => a,
        Err(e) => {
            eprintln!("native-agent: {e}\n{USAGE}");
            return ExitCode::from(2);
        }
    };
    match go(args) {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("native-agent: {e}");
            ExitCode::FAILURE
        }
    }
}
