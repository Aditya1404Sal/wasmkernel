;; SPDX-License-Identifier: MIT
;; Copyright (C) 2026 unkernel contributors
(module
  (import "unkernel" "wasm_switch_to" (func $switch (param i64 i64 i32 i32) (result i64)))
  (import "unkernel" "wasm_stack_drop" (func $stack_drop (param i64)))
  (import "test" "pick"  (func $pick  (param i64) (result i64 i32 i32)))  ;; me -> next, is_new, prev_dead
  (import "test" "dropping" (func $dropping (result i64)))                ;; a stack the model drops now; 0: none left
  (import "test" "depth" (func $depth (param i64) (result i32)))          ;; how deep `me` recurses first
  (import "test" "note"  (func $note  (param i64 i64)))                   ;; (me, the task that switched to me)
  (import "test" "sleepy" (func $sleepy))                                 ;; async; suspends only when a test asks
  (table (export "__indirect_function_table") 8 funcref)
  (memory (export "memory") 1)
  (func $loop (param $me i64) (local $next i64) (local $new i32) (local $dead i32) (local $drop i64)
    (loop $again
      (call $sleepy)
      (call $pick (local.get $me)) (local.set $dead) (local.set $new) (local.set $next)
      (block $drained
        (loop $drops
          (local.set $drop (call $dropping))
          (br_if $drained (i64.eqz (local.get $drop)))
          (call $stack_drop (local.get $drop))
          (br $drops)))
      (call $note (local.get $me)
        (call $switch (local.get $me) (local.get $next) (local.get $new) (local.get $dead)))
      (br $again)))
  (func $deep (param $me i64) (param $n i32)
    (if (i32.eqz (local.get $n)) (then (call $loop (local.get $me)))
      (else (call $deep (local.get $me) (i32.sub (local.get $n) (i32.const 1))))))
  (func (export "_start") (call $deep (i64.const 1) (call $depth (i64.const 1))))
  (func (export "ret_from_fork") (param $prev i64) (param $next i64)
    (call $note (local.get $next) (local.get $prev))
    (call $deep (local.get $next) (call $depth (local.get $next))))
  (func (export "returns_at_once")))
