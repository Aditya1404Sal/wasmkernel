;; SPDX-License-Identifier: MIT
;; Copyright (C) 2026 unkernel contributors
;; The same kernel as up.wat built for SMP: a shared memory, the four SMP imports and an extra
;; function before the others (it shifts the function indices, which the remap rewrites).
;; Prints "smp N" with N from wasm_cpu_count.
(module
  (import "unkernel" "wasm_cpu_count" (func $cpus (result i32)))
  (import "unkernel" "wasm_cpu_start" (func $cpu_start (param i32 i64) (result i32)))
  (import "unkernel" "wasm_init_flag" (func $init_flag (result i64)))
  (import "unkernel" "wasm_stack_drop" (func $stack_drop (param i64)))
  (import "wasi_snapshot_preview1" "fd_write" (func $fd_write (param i32 i32 i32 i32) (result i32)))
  (import "wasi_snapshot_preview1" "proc_exit" (func $exit (param i32)))
  (memory (export "memory") 2 2 shared)
  (data (i32.const 16) "smp N\0a")
  (func $secondary (param $cpu i32) (result i32)
    (call $stack_drop (call $init_flag))
    (call $cpu_start (local.get $cpu) (i64.const 0)))
  (func $say (param $at i32) (param $len i32)
    (i32.store (i32.const 0) (local.get $at))
    (i32.store (i32.const 4) (local.get $len))
    (drop (call $fd_write (i32.const 1) (i32.const 0) (i32.const 1) (i32.const 8))))
  (func $boot
    (i32.store8 (i32.const 20) (i32.add (i32.const 48) (call $cpus)))
    (call $say (i32.const 16) (i32.const 6)))
  (func (export "_start")
    (call $boot)
    (call $exit (i32.const 0))))
