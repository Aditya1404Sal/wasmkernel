// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The "not present" answers for the device imports this host does not serve (`.agents/kernel.md`,
//! Host interface), traps for imports this host does not know, and the fatal stubs of the imports
//! that only CPU 0 serves.

use std::io::Write;

use wasmtime::{Caller, Linker, Module, UnknownImportError};

use crate::cpu::{ExitNow, HostState};
use crate::mem::Ram;

// Linux errno values (the kernel's drivers read them), not WASI's.
const ENOENT: i32 = 2;
const ENODEV: i32 = 19;
const EOPNOTSUPP: i32 = 95;

/// Store data that knows the guest memory, for the stubs that write to it.
pub(crate) trait HasMemory {
    fn memory(&self) -> Option<&Ram>;
}

/// Every device import but the disks, the network, vsock and shm (kwvirtio's too), each with its
/// "not present" answer.
pub(crate) fn add_device_stubs<T: HasMemory + 'static>(
    linker: &mut Linker<T>,
) -> wasmtime::Result<()> {
    const U: &str = "unkernel";
    let nodev64 = -i64::from(ENODEV);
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
    // js/core/serial.ts with no port.
    linker.func_wrap(U, "wasm_driver_serial_init", move || -ENODEV)?;
    linker.func_wrap(U, "wasm_driver_serial_open", |_: i32| -ENODEV)?;
    linker.func_wrap(U, "wasm_driver_serial_close", |_: i32| {})?;
    linker.func_wrap(U, "wasm_driver_serial_set_signals", |_: i32, _: i32| {})?;
    linker.func_wrap(U, "wasm_driver_serial_config", |_: i32, _: i32, _: i32| {})?;
    linker.func_wrap(U, "wasm_driver_serial_write", |_: i32, _: i64, _: i32| 0i32)?;
    linker.func_wrap(U, "wasm_driver_serial_read", |_: i32, _: i64, _: i32| 0i32)?;
    linker.func_wrap(U, "wasm_driver_serial_status", |_: i32| 0i32)?;
    // js/core/bluetooth.ts with no adapter.
    linker.func_wrap(U, "wasm_driver_bt_init", || -ENODEV)?;
    linker.func_wrap(U, "wasm_driver_bt_status", || 0i32)?;
    linker.func_wrap(U, "wasm_driver_bt_info", |_: i32| -ENODEV)?;
    linker.func_wrap(U, "wasm_driver_bt_open", |_: i32| -ENODEV)?;
    linker.func_wrap(U, "wasm_driver_bt_close", |_: i32| {})?;
    linker.func_wrap(U, "wasm_driver_bt_send", |_: i32, _: i64, _: i32| -ENODEV)?;
    linker.func_wrap(U, "wasm_driver_bt_rx_len", |_: i32| 0i32)?;
    linker.func_wrap(U, "wasm_driver_bt_recv", |_: i32, _: i64, _: i32| 0i32)?;
    // js/core/camera.ts with no camera.
    linker.func_wrap(U, "wasm_driver_camera_init", move || nodev64)?;
    linker.func_wrap(
        U,
        "wasm_driver_camera_stream",
        |_: i32, _: i32, _: i32, _: i32, _: i32, _: i32, _: i32| {},
    )?;
    linker.func_wrap(
        U,
        "wasm_driver_camera_frame",
        |_: i64, _: i64, _: i64, _: i64| 0i64,
    )?;
    // js/core/usb.ts with no device.
    linker.func_wrap(U, "wasm_driver_usb_init", || -ENODEV)?;
    linker.func_wrap(U, "wasm_driver_usb_changed", || 0i32)?;
    linker.func_wrap(U, "wasm_driver_usb_port", |_: i32| 0i32)?;
    linker.func_wrap(U, "wasm_driver_usb_port_op", |_: i32, _: i32| -ENODEV)?;
    linker.func_wrap(U, "wasm_driver_usb_submit", |_: i64| -ENODEV)?;
    linker.func_wrap(U, "wasm_driver_usb_cancel", |_: i32| {})?;
    linker.func_wrap(U, "wasm_driver_usb_reap", |_: i64, _: i32| 0i32)?;
    // js/core/sound.ts capture with no microphone.
    linker.func_wrap(
        U,
        "wasm_driver_sound_capture_event",
        |_: i32, _: i32, _: i32, _: i32| {},
    )?;
    linker.func_wrap(U, "wasm_driver_sound_read", |_: i64, _: i64| 0i64)?;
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
    Ok(())
}

/// `wasm_dump_stacktrace`, which every CPU serves: an empty string, one 0 byte, and nothing when
/// the buffer is outside memory.
pub(crate) fn add_dump_stacktrace<T: HasMemory + 'static>(
    linker: &mut Linker<T>,
) -> wasmtime::Result<()> {
    linker.func_wrap(
        "unkernel",
        "wasm_dump_stacktrace",
        |mut c: Caller<'_, T>, buf: i64, max: i64| {
            let Some(ram) = c.data().memory().cloned() else {
                return;
            };
            let mut m = ram.view(&mut c);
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

/// Gives every function import of `module` that `linker` lacks a stub that ends the machine with
/// 255, as `js/core/cpu.ts` does for an import that only CPU 0's host serves.
pub(crate) fn stub_cpu0_only(
    linker: &mut Linker<HostState>,
    module: &Module,
    cpu: u32,
) -> wasmtime::Result<()> {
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
        let (m, n) = (missing.module(), missing.name());
        let why = format!("CPU {cpu}: the kernel called {m}.{n}, which only CPU 0's host serves");
        linker.func_new(m, n, ty, move |mut c, _, _| {
            c.data_mut().fatal(why.clone());
            Err(ExitNow.into())
        })?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use wasmtime::{Engine, Linker, Module, Store};

    struct Data(Option<Ram>);
    impl HasMemory for Data {
        fn memory(&self) -> Option<&Ram> {
            self.0.as_ref()
        }
    }

    const WAT: &str = r#"(module
      (import "unkernel" "wasm_driver_fb_init" (func $fb (result i64)))
      (import "unkernel" "wasm_driver_input_init" (func $input (result i64)))
      (import "unkernel" "wasm_driver_virtio_queue_set"
        (func $vq (param i32 i32 i32 i64 i64 i64) (result i32)))
      (import "unkernel" "wasm_driver_virtio_init" (func $vinit (param i32) (result i32)))
      (import "unkernel" "wasm_snapshot_point" (func $snap (param i32 i64 i64 i64) (result i32)))
      (import "unkernel" "wasm_dump_stacktrace" (func $dump (param i64 i64)))
      (import "unkernel" "future_thing" (func $future (param i32) (result i32)))
      (memory (export "memory") 1)
      (func (export "fb") (result i64) (call $fb))
      (func (export "input") (result i64) (call $input))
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
        add_dump_stacktrace(&mut linker).unwrap();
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
        assert_eq!(call(&mut store, "virtio_queue_set").unwrap(), -2);
        assert_eq!(call(&mut store, "virtio_init").unwrap(), 0);
        assert_eq!(call(&mut store, "snapshot").unwrap(), -95);
        let call64 = |store: &mut Store<Data>, name: &str| {
            inst.get_typed_func::<(), i64>(&mut *store, name)
                .unwrap()
                .call(&mut *store, ())
        };
        assert_eq!(call64(&mut store, "fb").unwrap(), -19);
        assert_eq!(call64(&mut store, "input").unwrap(), -19);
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
        store.data_mut().0 = Some(Ram::Plain(mem));
        mem.data_mut(&mut store)[16..18].fill(0xff);
        dump.call(&mut store, (16, 0)).unwrap();
        assert_eq!(&mem.data(&store)[16..18], [0xff, 0xff]);
        dump.call(&mut store, (16, 8)).unwrap();
        assert_eq!(&mem.data(&store)[16..18], [0, 0xff]);
        for at in [65_536, -1, i64::MAX] {
            dump.call(&mut store, (at, 8)).unwrap();
        }
    }

    // (import name, params, result type, expected answer); a "" result is no result.
    const NEW_DEVICES: [(&str, &str, &str, i64); 28] = [
        ("serial_init", "", "i32", -19),
        ("serial_open", "i32", "i32", -19),
        ("serial_close", "i32", "", 0),
        ("serial_set_signals", "i32 i32", "", 0),
        ("serial_config", "i32 i32 i32", "", 0),
        ("serial_write", "i32 i64 i32", "i32", 0),
        ("serial_read", "i32 i64 i32", "i32", 0),
        ("serial_status", "i32", "i32", 0),
        ("bt_init", "", "i32", -19),
        ("bt_status", "", "i32", 0),
        ("bt_info", "i32", "i32", -19),
        ("bt_open", "i32", "i32", -19),
        ("bt_close", "i32", "", 0),
        ("bt_send", "i32 i64 i32", "i32", -19),
        ("bt_rx_len", "i32", "i32", 0),
        ("bt_recv", "i32 i64 i32", "i32", 0),
        ("camera_init", "", "i64", -19),
        ("camera_stream", "i32 i32 i32 i32 i32 i32 i32", "", 0),
        ("camera_frame", "i64 i64 i64 i64", "i64", 0),
        ("usb_init", "", "i32", -19),
        ("usb_changed", "", "i32", 0),
        ("usb_port", "i32", "i32", 0),
        ("usb_port_op", "i32 i32", "i32", -19),
        ("usb_submit", "i64", "i32", -19),
        ("usb_cancel", "i32", "", 0),
        ("usb_reap", "i64 i32", "i32", 0),
        ("sound_capture_event", "i32 i32 i32 i32", "", 0),
        ("sound_read", "i64 i64", "i64", 0),
    ];

    #[test]
    fn new_device_imports_answer_not_present() {
        let mut wat = String::from("(module\n");
        for (name, params, result, _) in NEW_DEVICES {
            let p = params.split(' ').filter(|t| !t.is_empty());
            let p: String = p.map(|t| format!(" (param {t})")).collect();
            let r = if result.is_empty() {
                String::new()
            } else {
                format!(" (result {result})")
            };
            wat += &format!("(import \"unkernel\" \"wasm_driver_{name}\" (func ${name}{p}{r}))\n");
        }
        for (name, params, result, _) in NEW_DEVICES {
            let zeros: String = params
                .split(' ')
                .filter(|t| !t.is_empty())
                .map(|t| format!(" ({t}.const 0)"))
                .collect();
            let r = if result.is_empty() {
                String::new()
            } else {
                format!(" (result {result})")
            };
            wat += &format!("(func (export \"{name}\"){r} (call ${name}{zeros}))\n");
        }
        wat += ")";
        let engine = Engine::new(&crate::engine::config()).unwrap();
        let module = Module::new(&engine, &wat).unwrap();
        let mut linker = Linker::new(&engine);
        add_device_stubs(&mut linker).unwrap();
        let mut log = Vec::new();
        assert_eq!(
            stub_unknown_imports(&mut linker, &module, &mut log).unwrap(),
            0
        );
        let mut store = Store::new(&engine, Data(None));
        let inst = linker.instantiate(&mut store, &module).unwrap();
        for (name, _, result, want) in NEW_DEVICES {
            match result {
                "i32" => {
                    let f = inst.get_typed_func::<(), i32>(&mut store, name).unwrap();
                    assert_eq!(i64::from(f.call(&mut store, ()).unwrap()), want, "{name}");
                }
                "i64" => {
                    let f = inst.get_typed_func::<(), i64>(&mut store, name).unwrap();
                    assert_eq!(f.call(&mut store, ()).unwrap(), want, "{name}");
                }
                _ => {
                    let f = inst.get_typed_func::<(), ()>(&mut store, name).unwrap();
                    f.call(&mut store, ()).unwrap();
                }
            }
        }
    }
}
