// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The `wasmkernel:cpu` contract: versions, event codes and the struct offsets of kw_emu.h.

/// The semantics of `wit/cpu.wit`; a changed signature or meaning bumps it.
pub const WKCPU_VERSION: u32 = 1;
/// The layout version of kw_emu.h's `struct kw_regs` and `struct kw_cpu`.
pub const KW_ABI_VERSION: u32 = 7;
/// `run` result: execute one instruction with kwemu, then call `run` again.
pub const EMULATE: u32 = 0x100;

/// The core module name of the imports.
pub const IMPORT_MODULE: &str = "wasmkernel:cpu";
/// The device-probe import, in module `unkernel`.
pub const PROBE: &str = "wasm_driver_wkcpu_init";

/// `enum kw_event_kind`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u32)]
pub enum Event {
    Budget = 0,
    Syscall = 1,
    Fault = 2,
    Illegal = 3,
    Breakpoint = 4,
    Misaligned = 5,
    Interrupt = 6,
}

/// The access that faulted.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u32)]
pub enum AccessKind {
    Read = 0,
    Write = 1,
    Exec = 2,
}

/// Byte offsets in `struct kw_regs` (the whole struct is `SIZE` bytes).
pub mod regs {
    pub const X0: usize = 0;
    pub const SP: usize = 248;
    pub const PC: usize = 256;
    pub const NZCV: usize = 264;
    pub const FPCR: usize = 268;
    pub const FPSR: usize = 272;
    pub const TPIDR_EL0: usize = 280;
    pub const V0: usize = 288;
    pub const SIZE: usize = 800;
}

/// Byte offsets in `struct kw_cpu`. The kernel is wasm64 code with memory lowered to 32 bits,
/// so `irq_pending` is an 8-byte pointer.
pub mod cpu {
    pub const PHYS_BASE: usize = 0;
    pub const PGD: usize = 8;
    pub const IRQ_PENDING: usize = 16;
    pub const BUDGET: usize = 24;
    pub const ICOUNT: usize = 32;
    pub const EV_KIND: usize = 40;
    pub const EV_ACCESS: usize = 44;
    pub const EV_ADDR: usize = 48;
    pub const EV_INSN: usize = 56;
    pub const JIT_BUSY: usize = 64;
    pub const FLUSH_ALL: usize = 68;
}

/// The probe's answer: bits 0-7 the highest version, bits 8-15 the lowest.
pub fn probe_answer(low: u32, high: u32) -> i32 {
    (((low & 0xff) << 8) | (high & 0xff)) as i32
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeMap;

    /// A signature: parameter types and the result type (`void` for none).
    type Sig<'a> = (Vec<&'a str>, &'a str);

    /// The lines of `asm/wkcpu.h` in kernel patch 0002, without the two `+` of the nested diff.
    fn wkcpu_header(patch: &str) -> Vec<&str> {
        let mut lines = Vec::new();
        let (mut in_file, mut in_hunk) = (false, false);
        for line in patch.lines() {
            if let Some(files) = line.strip_prefix("+diff --git ") {
                in_file =
                    files == "a/arch/wasm/include/asm/wkcpu.h b/arch/wasm/include/asm/wkcpu.h";
                in_hunk = false;
            } else if in_file && line.starts_with("+@@ ") {
                in_hunk = true;
            } else if in_hunk && let Some(text) = line.strip_prefix("++") {
                lines.push(text);
            }
        }
        lines
    }

    /// `ret name(type a, type b) __wkcpu_import(import);` -> (import, signature).
    fn c_import(line: &str) -> Option<(&str, Sig<'_>)> {
        let (decl, rest) = line.split_once(" __wkcpu_import(")?;
        let import = rest.strip_suffix(");")?;
        let (head, params) = decl.strip_suffix(')')?.split_once('(')?;
        let result = head.split_whitespace().next()?;
        let types = params
            .split(", ")
            .filter(|p| *p != "void")
            .filter_map(|p| p.split_whitespace().next())
            .collect();
        Some((import, (types, result)))
    }

    /// `name: func(a: type, b: type) -> result;` -> (name, signature).
    fn wit_func(line: &str) -> Option<(&str, Sig<'_>)> {
        let (name, sig) = line.trim().split_once(": func(")?;
        let (params, rest) = sig.split_once(')')?;
        let result = rest
            .strip_prefix(" -> ")
            .map_or("void", |r| r.trim_end_matches(';'));
        let types = params
            .split(", ")
            .filter(|p| !p.is_empty())
            .map(|p| p.split_once(": ").map_or(p, |(_, t)| t))
            .collect();
        Some((name, (types, result)))
    }

    #[test]
    fn kw_regs_offsets_match_f1() {
        assert_eq!(regs::X0, 0);
        assert_eq!(regs::SP, 248);
        assert_eq!(regs::PC, 256);
        assert_eq!(regs::NZCV, 264);
        assert_eq!(regs::FPCR, 268);
        assert_eq!(regs::FPSR, 272);
        assert_eq!(regs::TPIDR_EL0, 280);
        assert_eq!(regs::V0, 288);
        assert_eq!(regs::SIZE, 800);
    }

    #[test]
    fn kw_cpu_offsets_with_8_byte_pointers() {
        assert_eq!(cpu::PHYS_BASE, 0);
        assert_eq!(cpu::PGD, 8);
        assert_eq!(cpu::IRQ_PENDING, 16);
        assert_eq!(cpu::BUDGET, 24);
        assert_eq!(cpu::ICOUNT, 32);
        assert_eq!(cpu::EV_KIND, 40);
        assert_eq!(cpu::EV_ACCESS, 44);
        assert_eq!(cpu::EV_ADDR, 48);
        assert_eq!(cpu::EV_INSN, 56);
        assert_eq!(cpu::JIT_BUSY, 64);
        assert_eq!(cpu::FLUSH_ALL, 68);
    }

    #[test]
    fn events_and_versions() {
        assert_eq!(WKCPU_VERSION, 1);
        assert_eq!(KW_ABI_VERSION, 7);
        assert_eq!(EMULATE, 0x100);
        assert_eq!(IMPORT_MODULE, "wasmkernel:cpu");
        assert_eq!(PROBE, "wasm_driver_wkcpu_init");
        let events = [
            (Event::Budget, 0),
            (Event::Syscall, 1),
            (Event::Fault, 2),
            (Event::Illegal, 3),
            (Event::Breakpoint, 4),
            (Event::Misaligned, 5),
            (Event::Interrupt, 6),
        ];
        for (e, n) in events {
            assert_eq!(e as u32, n);
        }
        assert_eq!(AccessKind::Read as u32, 0);
        assert_eq!(AccessKind::Write as u32, 1);
        assert_eq!(AccessKind::Exec as u32, 2);
    }

    #[test]
    fn probe_answer_packs_versions() {
        assert_eq!(probe_answer(1, 1), 0x0101);
        assert_eq!(probe_answer(3, 2), 0x0302);
        assert_eq!(probe_answer(0x1ff, 0), 0xff00);
    }

    #[test]
    fn wit_lists_the_contract() {
        let wit = include_str!("../wit/cpu.wit");
        assert!(wit.contains("package wasmkernel:cpu@1.0.0;"));
        for sig in [
            "probe: func() -> s32;",
            "select: func(version: u32, isa: u64) -> s32;",
            "run: func(cpu: u64, regs: u64) -> u32;",
            "set-pgd: func(cpu: u64, pgd: u64);",
            "flush: func(cpu: u64, start: u64, end: u64);",
            "kick: func(target: u32);",
            "reset: func(cpu: u64);",
            "time-map: func(dst: u64) -> s32;",
        ] {
            assert!(wit.contains(sig), "missing {sig}");
        }
    }

    #[test]
    fn wkcpu_header_matches_the_wit() {
        let patch = include_str!(
            "../../../kernel/patches/0002-wasm-run-user-code-on-a-host-cpu-engine.patch"
        );
        let header = wkcpu_header(patch);
        let has = |want: String| {
            assert!(
                header.contains(&want.as_str()),
                "asm/wkcpu.h lacks {want:?}"
            );
        };
        has(format!("#define WKCPU_VERSION {WKCPU_VERSION}"));
        has(format!("#define WKCPU_EMULATE {EMULATE:#x}"));
        has(format!(
            "\t__attribute__((import_module(\"{IMPORT_MODULE}\"), import_name(#name)))"
        ));
        has(format!("int {PROBE}(void) __unkernel_import({PROBE});"));

        let kernel: BTreeMap<_, _> = header
            .iter()
            .filter(|l| !l.starts_with('#'))
            .filter_map(|l| c_import(l))
            .collect();
        let mut wit: BTreeMap<_, _> = include_str!("../wit/cpu.wit")
            .lines()
            .filter_map(wit_func)
            .collect();
        // The probe is the kernel's `int` import of module "unkernel", checked above.
        assert_eq!(wit.remove("probe"), Some((vec![], "s32")));
        assert_eq!(kernel, wit);
    }
}
