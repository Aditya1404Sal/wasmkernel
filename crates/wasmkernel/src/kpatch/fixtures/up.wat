;; SPDX-License-Identifier: MIT
;; Copyright (C) 2026 unkernel contributors
;; A minimal UP kernel: prints "up" and exits 0. Its bytes are the base of the kernel patch tests.
(module
  (import "wasi_snapshot_preview1" "fd_write" (func $fd_write (param i32 i32 i32 i32) (result i32)))
  (import "wasi_snapshot_preview1" "proc_exit" (func $exit (param i32)))
  (memory (export "memory") 2)
  (data (i32.const 16) "up\0a")
  (func $say (param $at i32) (param $len i32)
    (i32.store (i32.const 0) (local.get $at))
    (i32.store (i32.const 4) (local.get $len))
    (drop (call $fd_write (i32.const 1) (i32.const 0) (i32.const 1) (i32.const 8))))
  (func $boot (call $say (i32.const 16) (i32.const 3)))
  (func (export "_start")
    (call $boot)
    (call $exit (i32.const 0))))
