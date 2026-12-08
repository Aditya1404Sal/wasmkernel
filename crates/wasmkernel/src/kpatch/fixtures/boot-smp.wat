;; SPDX-License-Identifier: MIT
;; Copyright (C) 2026 unkernel contributors
;; boot-up.wat built for SMP: a shared memory and the four SMP imports. Prints "smp N" with N from wasm_cpu_count.
(module
  (import "env" "memory" (memory 1 65536 shared))
  (import "wasi_snapshot_preview1" "proc_exit" (func $exit (param i32)))
  (import "wasi_snapshot_preview1" "fd_write" (func $write (param i32 i32 i32 i32) (result i32)))
  (import "unkernel" "wasm_switch_to" (func $switch (param i64 i64 i32 i32) (result i64)))
  (import "unkernel" "wasm_cpu_count" (func $count (result i32)))
  (import "unkernel" "wasm_cpu_start" (func $start (param i32 i64) (result i32)))
  (import "unkernel" "wasm_init_flag" (func $flag (result i64)))
  (import "unkernel" "wasm_stack_drop" (func $drop (param i64)))
  (global (export "__wasm_init_memory_flag") i32 (i32.const 2048))
  (table (export "__indirect_function_table") 1 funcref)
  (global (export "wasm_host_irqs") i32 (i32.const 1024))
  (global (export "_end") i32 (i32.const 4096))
  (data (i32.const 100) "smp N\0a")
  (func (export "ret_from_fork") (param i64 i64) unreachable)
  (func (export "_start")
    (i32.store8 (i32.const 104) (i32.add (i32.const 48) (call $count)))
    (i32.store (i32.const 0) (i32.const 100))
    (i32.store (i32.const 4) (i32.const 6))
    (drop (call $write (i32.const 1) (i32.const 0) (i32.const 1) (i32.const 8)))
    (call $exit (i32.const 0))))
