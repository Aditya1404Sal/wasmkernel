// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The engine settings of design 6.11 and the compile cache of the kernel.

use std::hash::{Hash, Hasher};
use std::os::unix::fs::{DirBuilderExt, MetadataExt};
use std::path::{Path, PathBuf};

use sha2::{Digest, Sha256};

/// The reference host's `base_config()` (wasm stack 1 MiB, fiber stack 4 MiB), Cranelift at speed.
pub(crate) fn config() -> wasmtime::Config {
    let mut cfg = wasmtime::Config::new();
    cfg.wasm_backtrace_max_frames(None)
        .max_wasm_stack(1 << 20)
        .async_stack_size(4 << 20)
        .cranelift_opt_level(wasmtime::OptLevel::Speed);
    cfg
}

fn euid() -> u32 {
    // SAFETY: geteuid has no preconditions and cannot fail.
    unsafe { libc::geteuid() }
}

/// Only a real directory (not a symlink) that is ours and that others cannot write is trusted.
fn dir_is_safe(dir: &Path) -> bool {
    let Ok(md) = std::fs::symlink_metadata(dir) else {
        return false;
    };
    md.is_dir() && md.uid() == euid() && md.mode() & 0o022 == 0
}

/// A cache file is loaded only when it is a regular file (not a symlink) that we own.
fn file_is_safe(file: &Path) -> bool {
    std::fs::symlink_metadata(file)
        .is_ok_and(|md| md.is_file() && md.uid() == euid() && md.mode() & 0o022 == 0)
}

fn cache_file(engine: &wasmtime::Engine, wasm: &[u8], dir: &Path) -> PathBuf {
    let sha: String = Sha256::digest(wasm)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
    let mut h = std::collections::hash_map::DefaultHasher::new();
    engine.precompile_compatibility_hash().hash(&mut h);
    dir.join(format!("{sha}-{:016x}.cwasm", h.finish()))
}

/// Compiles the kernel, or loads it from the cache: `<cache_dir>/<sha256 of wasm>-<Engine::precompile_compatibility_hash>.cwasm`.
pub(crate) fn kernel_module(
    engine: &wasmtime::Engine,
    wasm: &[u8],
    cache_dir: Option<&Path>,
) -> wasmtime::Result<wasmtime::Module> {
    let Some(dir) = cache_dir.filter(|d| dir_is_safe(d)) else {
        return wasmtime::Module::new(engine, wasm);
    };
    let file = cache_file(engine, wasm, dir);
    if file_is_safe(&file) {
        // SAFETY: a regular file we own, not writable by others, in a directory we own; written by Module::serialize.
        match unsafe { wasmtime::Module::deserialize_file(engine, &file) } {
            Ok(m) => return Ok(m),
            Err(_) => {
                let _ = std::fs::remove_file(&file);
            }
        }
    }
    let module = wasmtime::Module::new(engine, wasm)?;
    let tmp = file.with_extension(format!("tmp{}", std::process::id()));
    // A failed cache write only costs the next start a compile.
    if std::fs::write(&tmp, module.serialize()?).is_ok() && std::fs::rename(&tmp, &file).is_err() {
        let _ = std::fs::remove_file(&tmp);
    }
    Ok(module)
}

/// The choice of the cache path; a relative or empty `XDG_CACHE_HOME` is ignored, as the XDG spec says.
fn cache_dir_from(xdg: Option<PathBuf>, home: Option<PathBuf>, macos: bool) -> Option<PathBuf> {
    let abs = |p: PathBuf| p.is_absolute().then_some(p);
    let base = match xdg.and_then(abs) {
        Some(x) => x,
        None => {
            let home = home.and_then(abs)?;
            if macos {
                home.join("Library/Caches")
            } else {
                home.join(".cache")
            }
        }
    };
    Some(base.join("unkernel-wasmtime"))
}

/// `$XDG_CACHE_HOME/unkernel-wasmtime`, else `~/Library/Caches/unkernel-wasmtime` (macOS) or `~/.cache/unkernel-wasmtime`; made with mode 0700. None when there is no home.
pub(crate) fn default_cache_dir() -> Option<PathBuf> {
    let var = |k: &str| {
        std::env::var_os(k)
            .filter(|v| !v.is_empty())
            .map(PathBuf::from)
    };
    let base = match var("XDG_CACHE_HOME") {
        Some(x) => x,
        None => {
            let home = var("HOME")?;
            if cfg!(target_os = "macos") {
                home.join("Library/Caches")
            } else {
                home.join(".cache")
            }
        }
    };
    let dir = base.join("unkernel-wasmtime");
    std::fs::DirBuilder::new()
        .recursive(true)
        .mode(0o700)
        .create(&dir)
        .ok()?;
    Some(dir)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::os::unix::fs::PermissionsExt;
    use std::path::{Path, PathBuf};

    fn wasm(v: i32) -> Vec<u8> {
        wat::parse_str(format!(
            r#"(module (func (export "f") (result i32) (i32.const {v})))"#
        ))
        .unwrap()
    }
    fn dir(tag: &str) -> PathBuf {
        let d = std::env::temp_dir().join(format!("unk-engine-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).unwrap();
        std::fs::set_permissions(&d, std::fs::Permissions::from_mode(0o700)).unwrap();
        d
    }
    fn list(d: &Path) -> Vec<String> {
        std::fs::read_dir(d)
            .unwrap()
            .map(|e| e.unwrap().file_name().into_string().unwrap())
            .collect()
    }
    fn call_f(e: &wasmtime::Engine, m: &wasmtime::Module) -> i32 {
        let mut s = wasmtime::Store::new(e, ());
        let i = wasmtime::Instance::new(&mut s, m, &[]).unwrap();
        i.get_typed_func::<(), i32>(&mut s, "f")
            .unwrap()
            .call(&mut s, ())
            .unwrap()
    }

    #[test]
    fn second_load_comes_from_the_cache() {
        let (e, small, dir) = (
            wasmtime::Engine::new(&config()).unwrap(),
            wasm(7),
            dir("second"),
        );
        kernel_module(&e, &small, Some(&dir)).unwrap();
        let files = list(&dir);
        assert_eq!(files.len(), 1);
        assert!(files[0].ends_with(".cwasm"));
        let m = kernel_module(&e, &small, Some(&dir)).unwrap();
        assert_eq!(call_f(&e, &m), 7);
        assert_eq!(list(&dir).len(), 1);
    }
    #[test]
    fn a_broken_cache_file_is_replaced() {
        let (e, small, dir) = (
            wasmtime::Engine::new(&config()).unwrap(),
            wasm(7),
            dir("broken"),
        );
        kernel_module(&e, &small, Some(&dir)).unwrap();
        let f = dir.join(&list(&dir)[0]);
        std::fs::write(&f, b"junk").unwrap();
        let m = kernel_module(&e, &small, Some(&dir)).unwrap();
        assert_eq!(call_f(&e, &m), 7);
        assert_ne!(std::fs::read(&f).unwrap(), b"junk");
    }
    #[test]
    fn another_kernel_gets_another_file() {
        let (e, dir) = (wasmtime::Engine::new(&config()).unwrap(), dir("another"));
        let a = kernel_module(&e, &wasm(7), Some(&dir)).unwrap();
        let b = kernel_module(&e, &wasm(8), Some(&dir)).unwrap();
        assert_eq!(list(&dir).len(), 2);
        assert_eq!((call_f(&e, &a), call_f(&e, &b)), (7, 8));
    }
    #[test]
    fn a_cache_directory_that_others_can_write_is_not_used() {
        let (e, dir) = (wasmtime::Engine::new(&config()).unwrap(), dir("open"));
        std::fs::set_permissions(&dir, std::fs::Permissions::from_mode(0o777)).unwrap();
        let m = kernel_module(&e, &wasm(7), Some(&dir)).unwrap();
        assert_eq!(call_f(&e, &m), 7);
        assert!(list(&dir).is_empty());
    }
    #[test]
    fn a_cache_directory_that_is_a_symlink_is_not_used() {
        let (e, real, base) = (
            wasmtime::Engine::new(&config()).unwrap(),
            dir("real"),
            dir("linkbase"),
        );
        let link = base.join("link");
        std::os::unix::fs::symlink(&real, &link).unwrap();
        let m = kernel_module(&e, &wasm(7), Some(&link)).unwrap();
        assert_eq!(call_f(&e, &m), 7);
        assert!(list(&real).is_empty());
    }
    #[test]
    fn a_cache_file_that_is_a_symlink_is_not_loaded() {
        let (e, dir) = (wasmtime::Engine::new(&config()).unwrap(), dir("filelink"));
        kernel_module(&e, &wasm(7), Some(&dir)).unwrap();
        let f = dir.join(&list(&dir)[0]);
        let target = dir.join("target");
        std::fs::rename(&f, &target).unwrap();
        std::os::unix::fs::symlink(&target, &f).unwrap();
        let m = kernel_module(&e, &wasm(7), Some(&dir)).unwrap();
        assert_eq!(call_f(&e, &m), 7);
    }
    #[test]
    fn a_relative_xdg_cache_home_is_ignored() {
        let p = |s: &str| Some(PathBuf::from(s));
        assert_eq!(
            cache_dir_from(p("rel/x"), p("/h"), false),
            p("/h/.cache/unkernel-wasmtime")
        );
        assert_eq!(
            cache_dir_from(p(""), p("/h"), true),
            p("/h/Library/Caches/unkernel-wasmtime")
        );
        assert_eq!(
            cache_dir_from(p("/x"), p("/h"), false),
            p("/x/unkernel-wasmtime")
        );
        assert_eq!(cache_dir_from(None, None, false), None);
    }
    #[test]
    fn no_cache_directory_still_compiles() {
        let e = wasmtime::Engine::new(&config()).unwrap();
        assert_eq!(call_f(&e, &kernel_module(&e, &wasm(7), None).unwrap()), 7);
    }
}
