// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The machine options of a sandbox and of its base.

use std::sync::Arc;

use wasmkernel::{DataArg, Distro, KernelSet, Net, Options, Snapshot, Vsock, default_cache_dir};

use crate::config::Config;

/// The machine every sandbox of `cfg` runs; `restore` is the state it starts from.
pub(crate) fn options(
    cfg: &Config,
    set: &KernelSet,
    net: Net,
    restore: Option<Arc<Snapshot>>,
    data: Option<DataArg>,
) -> Options {
    Options {
        kernel: Some(set.kernel().to_path_buf()),
        distro: Distro::File {
            path: set.image().to_path_buf(),
            sha256: Some(set.image_sha256().to_string()),
        },
        cpus: cfg.cpus,
        mem_mib: cfg.memory_mib,
        jit: true,
        jit_budget: Some(cfg.limits.jit_budget),
        jit_reset: true,
        max_tasks: Some(cfg.limits.max_tasks),
        cpu_engine: cfg.cpu_engine,
        aslr: false,
        vsock: Some(Vsock::closed()),
        shm: None,
        net: Some(net),
        cache_dir: cfg.cache_dir.clone().or_else(default_cache_dir),
        disks: Vec::new(),
        data,
        restore,
        ..Options::default()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use wasmkernel::{CpuEngine, NetBackendKind};

    #[test]
    fn config_passes_cpu_engine() {
        assert_eq!(Config::default().cpu_engine, CpuEngine::Kwemu);
        let dir = std::env::temp_dir().join(format!("wks-engine-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let (k, i) = (dir.join("k.wasm"), dir.join("i.erofs"));
        std::fs::write(&k, b"kernel").unwrap();
        std::fs::write(&i, b"image").unwrap();
        let zero = "0".repeat(64);
        let set = KernelSet::new(&k, &zero, &i, &zero).unwrap();
        for engine in [CpuEngine::Kwemu, CpuEngine::Auto, CpuEngine::Native] {
            let cfg = Config {
                cpu_engine: engine,
                ..Config::default()
            };
            let net = Net::cli(NetBackendKind::Direct, None);
            assert_eq!(options(&cfg, &set, net, None, None).cpu_engine, engine);
        }
        let _ = std::fs::remove_dir_all(&dir);
    }
}
