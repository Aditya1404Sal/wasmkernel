// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The "not present" answers for every device import (`.agents/kernel.md`, Host interface), and
//! traps for imports this host does not know.

use std::io::Write;

use wasmtime::{Caller, Linker, Memory, UnknownImportError};

use crate::mem::GuestMem;

// Linux errno values (the kernel's drivers read them), not WASI's.
const ENOENT: i32 = 2;
const ENODEV: i32 = 19;
const EOPNOTSUPP: i32 = 95;

/// Store data that knows the guest memory, for the stubs that write to it.
pub(crate) trait HasMemory {
    fn memory(&self) -> Option<Memory>;
}

/// Every device import, kwvirtio's too, with its "not present" answer.
pub(crate) fn add_device_stubs<T: HasMemory + 'static>(
    linker: &mut Linker<T>,
) -> wasmtime::Result<()> {
    const U: &str = "unkernel";
    let nodev64 = -i64::from(ENODEV);
    linker.func_wrap(U, "wasm_driver_block_info", |_: i32, _: i64| -ENODEV)?;
    linker.func_wrap(U, "wasm_driver_block_submit", |_: i64| -ENODEV)?;
    linker.func_wrap(U, "wasm_driver_block_reap", || 0i64)?;
    linker.func_wrap(U, "wasm_driver_net_init", |_: i64| -1i64)?;
    linker.func_wrap(U, "wasm_driver_net_send", |_: i64, len: i64| len)?;
    linker.func_wrap(U, "wasm_driver_net_rx_len", || 0i64)?;
    linker.func_wrap(U, "wasm_driver_net_recv", |_: i64, _: i64| 0i64)?;
    linker.func_wrap(U, "wasm_driver_fb_init", move || nodev64)?;
    linker.func_wrap(U, "wasm_driver_fb_mode", || 0i32)?;
    linker.func_wrap(
        U,
        "wasm_driver_fb_attach",
        |_: i64, _: i32, _: i32, _: i32, _: i32| -ENODEV,
    )?;
    linker.func_wrap(U, "wasm_driver_input_init", move || nodev64)?;
    linker.func_wrap(U, "wasm_driver_input_read", |_: i64, _: i64| 0i64)?;
    linker.func_wrap(U, "wasm_driver_input_state", |_: i32| {})?;
    linker.func_wrap(U, "wasm_driver_sound_init", move || nodev64)?;
    linker.func_wrap(
        U,
        "wasm_driver_sound_event",
        |_: i32, _: i32, _: i32, _: i32| {},
    )?;
    linker.func_wrap(U, "wasm_driver_sound_write", |_: i64, len: i64| len)?;
    linker.func_wrap(U, "wasm_driver_vsock_init", |_: i32, _: i32| -ENODEV)?;
    linker.func_wrap(U, "wasm_driver_vsock_send", |_: i64, _: i64, _: i32| {
        -ENODEV
    })?;
    linker.func_wrap(U, "wasm_driver_vsock_rx_len", || 0i32)?;
    linker.func_wrap(U, "wasm_driver_vsock_recv", |_: i64, _: i32| 0i32)?;
    linker.func_wrap(U, "wasm_driver_vsock_keep", |_: i32, _: i32| 0i32)?;
    linker.func_wrap(U, "wasm_driver_shm_init", |_: i32| -ENODEV)?;
    linker.func_wrap(U, "wasm_driver_shm_request", |_: i64, _: i32| 0i32)?;
    linker.func_wrap(
        U,
        "wasm_driver_shm_attach",
        |_: i32, _: i32, _: i32, _: i64, _: i64, _: i32| {},
    )?;
    linker.func_wrap(U, "wasm_driver_shm_detach", |_: i32| {})?;
    linker.func_wrap(U, "wasm_driver_shm_reply", |_: i32, _: i32| {})?;
    // kwvirtio with no device: the answers of js/core/virtio.ts for an empty slot.
    linker.func_wrap(U, "wasm_driver_virtio_init", |_: i32| 0i32)?;
    linker.func_wrap(U, "wasm_driver_virtio_features", |_: i32| 0i64)?;
    linker.func_wrap(U, "wasm_driver_virtio_set_features", |_: i32, _: i64| {
        -ENODEV
    })?;
    linker.func_wrap(
        U,
        "wasm_driver_virtio_config",
        |_: i32, _: i32, _: i64, _: i32, _: i32| {},
    )?;
    linker.func_wrap(U, "wasm_driver_virtio_status", |_: i32, _: i32| {})?;
    linker.func_wrap(U, "wasm_driver_virtio_queue_max", |_: i32, _: i32| 0i32)?;
    linker.func_wrap(
        U,
        "wasm_driver_virtio_queue_set",
        |_: i32, _: i32, _: i32, _: i64, _: i64, _: i64| -ENOENT,
    )?;
    linker.func_wrap(U, "wasm_driver_virtio_interrupt", |_: i32| 0i32)?;
    linker.func_wrap(U, "wasm_driver_virtio_notify", |_: i32, _: i32| {})?;
    linker.func_wrap(
        U,
        "wasm_snapshot_point",
        |_: i32, _: i64, _: i64, _: i64| -EOPNOTSUPP,
    )?;
    // An empty string: one 0 byte, and nothing when the buffer is outside memory.
    linker.func_wrap(
        U,
        "wasm_dump_stacktrace",
        |mut c: Caller<'_, T>, buf: i64, max: i64| {
            let Some(memory) = c.data().memory() else {
                return;
            };
            let mut m = GuestMem::new(memory.data_mut(&mut c));
            if max > 0
                && let Ok(b) = m.get_mut(buf as u64, 1)
            {
                b[0] = 0;
            }
        },
    )?;
    Ok(())
}

/// Gives every function import that `linker` lacks a function that traps with "unknown import M.N";
/// one log line each. Returns how many. A missing import of another kind is left to instantiation.
pub(crate) fn stub_unknown_imports<T: 'static>(
    linker: &mut Linker<T>,
    module: &wasmtime::Module,
    log: &mut dyn Write,
) -> wasmtime::Result<usize> {
    let mut stubbed = 0;
    // Each round defines the first missing import, so this ends after at most one round per import.
    for _ in 0..=module.imports().len() {
        let Err(e) = linker.instantiate_pre(module) else {
            break;
        };
        let Some(missing) = e.downcast_ref::<UnknownImportError>() else {
            break;
        };
        let Some(ty) = missing.ty().func().cloned() else {
            break;
        };
        let what = format!("{}.{}", missing.module(), missing.name());
        let _ = writeln!(log, "[host] unknown import {what}: it traps when called");
        let msg = format!("unknown import {what}");
        linker.func_new(missing.module(), missing.name(), ty, move |_, _, _| {
            Err(wasmtime::Error::msg(msg.clone()))
        })?;
        stubbed += 1;
    }
    Ok(stubbed)
}

#[cfg(test)]
mod tests {
    use super::*;
    use wasmtime::{Engine, Linker, Memory, Module, Store};

    struct Data(Option<Memory>);
    impl HasMemory for Data {
        fn memory(&self) -> Option<Memory> {
            self.0
        }
    }

    const WAT: &str = r#"(module
      (import "unkernel" "wasm_driver_block_info" (func $block (param i32 i64) (result i32)))
      (import "unkernel" "wasm_driver_net_init" (func $net (param i64) (result i64)))
      (import "unkernel" "wasm_driver_virtio_queue_set"
        (func $vq (param i32 i32 i32 i64 i64 i64) (result i32)))
      (import "unkernel" "wasm_driver_virtio_init" (func $vinit (param i32) (result i32)))
      (import "unkernel" "wasm_snapshot_point" (func $snap (param i32 i64 i64 i64) (result i32)))
      (import "unkernel" "wasm_dump_stacktrace" (func $dump (param i64 i64)))
      (import "unkernel" "future_thing" (func $future (param i32) (result i32)))
      (memory (export "memory") 1)
      (func (export "block") (result i32) (call $block (i32.const 0) (i64.const 0)))
      (func (export "net") (result i64) (call $net (i64.const 0)))
      (func (export "virtio_queue_set") (result i32)
        (call $vq (i32.const 0) (i32.const 0) (i32.const 8) (i64.const 0) (i64.const 0) (i64.const 0)))
      (func (export "virtio_init") (result i32) (call $vinit (i32.const 0)))
      (func (export "snapshot") (result i32)
        (call $snap (i32.const 0) (i64.const 0) (i64.const 0) (i64.const 0)))
      (func (export "dump") (param i64 i64) (call $dump (local.get 0) (local.get 1)))
      (func (export "future") (result i32) (call $future (i32.const 1))))"#;

    #[test]
    fn stubs_answer_not_present_and_unknown_imports_trap() {
        let engine = Engine::new(&crate::engine::config()).unwrap();
        let module = Module::new(&engine, WAT).unwrap();
        let mut linker = Linker::new(&engine);
        add_device_stubs(&mut linker).unwrap();
        let mut log = Vec::new();
        assert_eq!(
            stub_unknown_imports(&mut linker, &module, &mut log).unwrap(),
            1
        );
        let log = String::from_utf8(log).unwrap();
        assert!(
            log.contains("[host] unknown import unkernel.future_thing"),
            "{log}"
        );
        assert_eq!(log.lines().count(), 1, "{log}");

        let mut store = Store::new(&engine, Data(None));
        let inst = linker.instantiate(&mut store, &module).unwrap();
        let call = |store: &mut Store<Data>, name: &str| {
            inst.get_typed_func::<(), i32>(&mut *store, name)
                .unwrap()
                .call(&mut *store, ())
        };
        assert_eq!(call(&mut store, "block").unwrap(), -19);
        assert_eq!(call(&mut store, "virtio_queue_set").unwrap(), -2);
        assert_eq!(call(&mut store, "virtio_init").unwrap(), 0);
        assert_eq!(call(&mut store, "snapshot").unwrap(), -95);
        let net = inst.get_typed_func::<(), i64>(&mut store, "net").unwrap();
        assert_eq!(net.call(&mut store, ()).unwrap(), -1);
        let e = call(&mut store, "future").unwrap_err();
        assert!(
            format!("{e:?}").contains("unknown import unkernel.future_thing"),
            "{e:?}"
        );

        // wasm_dump_stacktrace writes one 0 byte when max > 0, and nothing outside memory.
        let dump = inst
            .get_typed_func::<(i64, i64), ()>(&mut store, "dump")
            .unwrap();
        dump.call(&mut store, (16, 8)).unwrap();
        let mem = inst.get_memory(&mut store, "memory").unwrap();
        store.data_mut().0 = Some(mem);
        mem.data_mut(&mut store)[16..18].fill(0xff);
        dump.call(&mut store, (16, 0)).unwrap();
        assert_eq!(&mem.data(&store)[16..18], [0xff, 0xff]);
        dump.call(&mut store, (16, 8)).unwrap();
        assert_eq!(&mem.data(&store)[16..18], [0, 0xff]);
        for at in [65_536, -1, i64::MAX] {
            dump.call(&mut store, (at, 8)).unwrap();
        }
    }
}
