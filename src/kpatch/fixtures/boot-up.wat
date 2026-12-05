;; SPDX-License-Identifier: MIT
;; Copyright (C) 2026 unkernel contributors
;; A UP kernel the host can boot (an imported memory, the exports it checks): prints "up".
(module
  (import "env" "memory" (memory 1 65536))
  (import "wasi_snapshot_preview1" "proc_exit" (func $exit (param i32)))
  (import "wasi_snapshot_preview1" "fd_write" (func $write (param i32 i32 i32 i32) (result i32)))
  (import "unkernel" "wasm_switch_to" (func $switch (param i64 i64 i32 i32) (result i64)))
  (table (export "__indirect_function_table") 1 funcref)
  (global (export "wasm_host_irqs") i32 (i32.const 1024))
  (global (export "_end") i32 (i32.const 4096))
  (data (i32.const 100) "up\0a")
  (func (export "ret_from_fork") (param i64 i64) unreachable)
  (func (export "_start")
    (i32.store (i32.const 0) (i32.const 100))
    (i32.store (i32.const 4) (i32.const 3))
    (drop (call $write (i32.const 1) (i32.const 0) (i32.const 1) (i32.const 8)))
    (call $exit (i32.const 0))))
