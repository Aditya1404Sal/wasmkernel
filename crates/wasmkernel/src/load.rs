// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Reads the kernel file: the bundle sections of `kernel/tools/bundle.mjs` and the memory import.

use std::fmt;

use wasmkernel_lane::contract;

pub(crate) struct KernelFile {
    pub wasm: Vec<u8>,
    pub initrd: Option<Vec<u8>>,
    pub cmdline: Option<String>,
    pub datadisk: Option<Vec<u8>>,
}

#[derive(Clone, Debug, PartialEq)]
pub(crate) enum LoadError {
    NotWasm,
    BadSection,
    NoMemoryImport,
    Memory64,
    MemoryOutOfRange {
        pages: u64,
        min: u64,
        max: u64,
    },
    /// Bytes: the initrd, the guest memory, the kernel's `_end`.
    InitrdTooLarge {
        initrd: u64,
        mem: u64,
        end: u64,
    },
}

impl fmt::Display for LoadError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NotWasm => write!(f, "this file is not a WebAssembly module"),
            Self::BadSection => write!(f, "the kernel file has a damaged section"),
            Self::NoMemoryImport => write!(f, "this kernel does not import a memory"),
            Self::Memory64 => write!(
                f,
                "this kernel imports a 64-bit memory, which this host does not support"
            ),
            Self::MemoryOutOfRange { pages, min, max } => {
                write!(
                    f,
                    "{pages} wasm pages of memory is outside what this kernel accepts ({min} to {max})"
                )
            }
            Self::InitrdTooLarge { initrd, mem, end } => {
                const MIB: u64 = 1 << 20;
                // `end` comes from the file: saturate, never overflow.
                let need = end.saturating_add(32 * MIB).saturating_add(*initrd);
                write!(
                    f,
                    "not enough memory for the {:.1} MiB initrd (have {} MiB, need at least {} MiB)",
                    *initrd as f64 / MIB as f64,
                    mem / MIB,
                    need.div_ceil(MIB).saturating_add(1)
                )
            }
        }
    }
}

impl std::error::Error for LoadError {}

/// A LEB128 u32 at `*pos`; moves `*pos` past it.
fn leb_u32(b: &[u8], pos: &mut usize) -> Result<u32, LoadError> {
    let (mut v, mut shift) = (0u64, 0);
    loop {
        let byte = *b.get(*pos).ok_or(LoadError::BadSection)?;
        *pos += 1;
        v |= u64::from(byte & 0x7f) << shift;
        if byte & 0x80 == 0 {
            return u32::try_from(v).map_err(|_| LoadError::BadSection);
        }
        shift += 7;
        if shift > 28 {
            return Err(LoadError::BadSection);
        }
    }
}

pub(crate) fn read_kernel_file(wasm: Vec<u8>) -> Result<KernelFile, LoadError> {
    if wasm.len() < 8 || &wasm[..4] != b"\0asm" {
        return Err(LoadError::NotWasm);
    }
    let (mut initrd, mut cmdline, mut datadisk) = (None, None, None);
    let mut pos = 8;
    while pos < wasm.len() {
        let id = wasm[pos];
        pos += 1;
        let size = leb_u32(&wasm, &mut pos)? as usize;
        let end = pos
            .checked_add(size)
            .filter(|&e| e <= wasm.len())
            .ok_or(LoadError::BadSection)?;
        if id == 0 {
            let mut p = pos;
            let nlen = leb_u32(&wasm[..end], &mut p)? as usize;
            let name_end = p
                .checked_add(nlen)
                .filter(|&e| e <= end)
                .ok_or(LoadError::BadSection)?;
            let name = &wasm[p..name_end];
            let data = &wasm[name_end..end];
            match name {
                b"unkernel.initrd" => initrd = Some(data.to_vec()),
                b"unkernel.datadisk" => datadisk = Some(data.to_vec()),
                b"unkernel.cmdline" => {
                    cmdline =
                        Some(String::from_utf8(data.to_vec()).map_err(|_| LoadError::BadSection)?)
                }
                _ => {}
            }
        }
        pos = end;
    }
    Ok(KernelFile {
        wasm,
        initrd,
        cmdline,
        datadisk,
    })
}

/// The first section `id` of the module; None for bad bytes or no such section.
fn section(wasm: &[u8], id: u8) -> Option<&[u8]> {
    if wasm.len() < 8 || &wasm[..4] != b"\0asm" {
        return None;
    }
    let mut pos = 8;
    while pos < wasm.len() {
        let this = wasm[pos];
        pos += 1;
        let size = leb_u32(wasm, &mut pos).ok()?;
        let end = pos
            .checked_add(size as usize)
            .filter(|&e| e <= wasm.len())?;
        if this == id {
            return Some(&wasm[pos..end]);
        }
        pos = end;
    }
    None
}

/// Whether `text` lies in the module's data section (a snapshot's fingerprint, the kernel's
/// banner), not in a custom section; true for empty `text`, false for bad bytes.
pub(crate) fn data_holds(wasm: &[u8], text: &[u8]) -> bool {
    if text.is_empty() {
        return true;
    }
    section(wasm, 11).is_some_and(|d| d.windows(text.len()).any(|w| w == text))
}

/// Whether the code section holds the bytes of `atomic.fence` (0xFE 0x03 0x00). False proves a
/// module without fences; true can also be an immediate's bytes.
pub(crate) fn code_may_fence(wasm: &[u8]) -> bool {
    section(wasm, 10).is_some_and(|c| c.windows(3).any(|w| w == [0xfe, 0x03, 0x00]))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct KernelKind {
    pub smp: bool,
    pub shared: bool,
    /// It imports the native lane's probe (kernel set R).
    pub lane: bool,
}

/// A LEB128 of up to 10 bytes (a u64 limit or a heap type); only skipped.
fn skip_leb(b: &[u8], pos: &mut usize) -> Result<(), LoadError> {
    for _ in 0..10 {
        let byte = *b.get(*pos).ok_or(LoadError::BadSection)?;
        *pos += 1;
        if byte & 0x80 == 0 {
            return Ok(());
        }
    }
    Err(LoadError::BadSection)
}

/// Skips a limits entry; returns its flags byte.
fn skip_limits(b: &[u8], pos: &mut usize) -> Result<u8, LoadError> {
    let flags = *b.get(*pos).ok_or(LoadError::BadSection)?;
    *pos += 1;
    skip_leb(b, pos)?;
    if flags & 1 != 0 {
        skip_leb(b, pos)?;
    }
    if flags & 8 != 0 {
        skip_leb(b, pos)?;
    }
    Ok(flags)
}

/// Skips a value or reference type; `(ref null? ht)` carries a heap type.
fn skip_valtype(b: &[u8], pos: &mut usize) -> Result<(), LoadError> {
    let t = *b.get(*pos).ok_or(LoadError::BadSection)?;
    *pos += 1;
    if t == 0x63 || t == 0x64 {
        skip_leb(b, pos)?;
    }
    Ok(())
}

/// Reads the import section: `unkernel.wasm_cpu_start` makes the kernel SMP, `env.memory`'s
/// flags say whether its memory is shared (`js/core/kernel.ts`), the lane's probe gives `lane`.
/// Never panics on bad bytes.
pub(crate) fn kernel_kind(wasm: &[u8]) -> Result<KernelKind, LoadError> {
    if wasm.len() < 8 || &wasm[..4] != b"\0asm" {
        return Err(LoadError::NotWasm);
    }
    let mut kind = KernelKind {
        smp: false,
        shared: false,
        lane: false,
    };
    let mut pos = 8;
    while pos < wasm.len() {
        let id = wasm[pos];
        pos += 1;
        let size = leb_u32(wasm, &mut pos)? as usize;
        let end = pos
            .checked_add(size)
            .filter(|&e| e <= wasm.len())
            .ok_or(LoadError::BadSection)?;
        if id == 2 {
            let b = &wasm[..end];
            let name = |pos: &mut usize| -> Result<std::ops::Range<usize>, LoadError> {
                let n = leb_u32(b, pos)? as usize;
                let e = pos
                    .checked_add(n)
                    .filter(|&e| e <= b.len())
                    .ok_or(LoadError::BadSection)?;
                let r = *pos..e;
                *pos = e;
                Ok(r)
            };
            for _ in 0..leb_u32(b, &mut pos)? {
                let module = name(&mut pos)?;
                let field = name(&mut pos)?;
                let k = *b.get(pos).ok_or(LoadError::BadSection)?;
                pos += 1;
                let (m, f) = (&b[module], &b[field]);
                match k {
                    0 => skip_leb(b, &mut pos)?,
                    1 => {
                        skip_valtype(b, &mut pos)?;
                        skip_limits(b, &mut pos)?;
                    }
                    2 => {
                        let flags = skip_limits(b, &mut pos)?;
                        if m == b"env" && f == b"memory" {
                            kind.shared = flags & 2 != 0;
                        }
                    }
                    3 => {
                        skip_valtype(b, &mut pos)?;
                        pos += 1;
                    }
                    4 => {
                        pos += 1;
                        skip_leb(b, &mut pos)?;
                    }
                    _ => return Err(LoadError::BadSection),
                }
                if pos > end {
                    return Err(LoadError::BadSection);
                }
                if k == 0 && m == b"unkernel" && f == b"wasm_cpu_start" {
                    kind.smp = true;
                }
                if k == 0 && m == b"unkernel" && f == contract::PROBE.as_bytes() {
                    kind.lane = true;
                }
            }
        }
        pos = end;
    }
    Ok(kind)
}

/// The pages of the memory to give the kernel: `mem_mib` MiB, within the import's limits and 65536 pages.
pub(crate) fn memory_pages(module: &wasmtime::Module, mem_mib: u64) -> Result<u32, LoadError> {
    check_pages(module, mem_mib.saturating_mul(16))
}

/// `pages` 64 KiB pages when the import's limits and 65536 pages allow them (a snapshot's size).
pub(crate) fn check_pages(module: &wasmtime::Module, pages: u64) -> Result<u32, LoadError> {
    let ty = module
        .imports()
        .find_map(|i| i.ty().memory().cloned())
        .ok_or(LoadError::NoMemoryImport)?;
    if ty.is_64() {
        return Err(LoadError::Memory64);
    }
    let (min, max) = (ty.minimum(), ty.maximum().map_or(65536, |m| m.min(65536)));
    if pages < min || pages > max {
        return Err(LoadError::MemoryOutOfRange { pages, min, max });
    }
    Ok(pages as u32)
}

/// The initrd goes at the top of memory; it must leave 32 MiB above the kernel's end
/// (`js/core/kernel.ts`).
pub(crate) fn check_initrd_fits(
    mem_bytes: u64,
    initrd_len: u64,
    end_addr: u64,
) -> Result<(), LoadError> {
    let too_large = LoadError::InitrdTooLarge {
        initrd: initrd_len,
        mem: mem_bytes,
        end: end_addr,
    };
    let free = mem_bytes
        .checked_sub(initrd_len)
        .ok_or_else(|| too_large.clone())?;
    if free / 4096 * 4096 >= end_addr.saturating_add(32 << 20) {
        Ok(())
    } else {
        Err(too_large)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn leb(mut n: usize, out: &mut Vec<u8>) {
        loop {
            let b = (n & 0x7f) as u8;
            n >>= 7;
            if n == 0 {
                out.push(b);
                break;
            }
            out.push(b | 0x80);
        }
    }
    fn module_with(sections: &[(&str, &[u8])]) -> Vec<u8> {
        let mut v = b"\0asm\x01\0\0\0".to_vec();
        for (name, data) in sections {
            let mut body = Vec::new();
            leb(name.len(), &mut body);
            body.extend_from_slice(name.as_bytes());
            body.extend_from_slice(data);
            v.push(0);
            leb(body.len(), &mut v);
            v.extend_from_slice(&body);
        }
        v
    }
    fn engine() -> wasmtime::Engine {
        wasmtime::Engine::new(&crate::engine::config()).unwrap()
    }
    fn m(wat: &str) -> wasmtime::Module {
        wasmtime::Module::new(&engine(), wat).unwrap()
    }

    #[test]
    fn reads_bundle_sections() {
        let k = read_kernel_file(module_with(&[
            ("unkernel.initrd", b"CPIO"),
            ("unkernel.cmdline", b"console=hvc0 rdinit=/init"),
            ("unkernel.datadisk", b"x"),
            ("unkernel.kernel.smp.kwpatch", b"y"),
        ]))
        .unwrap();
        assert_eq!(k.initrd.as_deref(), Some(&b"CPIO"[..]));
        assert_eq!(k.cmdline.as_deref(), Some("console=hvc0 rdinit=/init"));
        assert_eq!(k.datadisk.as_deref(), Some(&b"x"[..]));
    }
    #[test]
    fn plain_build_has_no_bundle() {
        let k = read_kernel_file(module_with(&[])).unwrap();
        assert!(k.initrd.is_none() && k.cmdline.is_none() && k.datadisk.is_none());
    }
    #[test]
    fn rejects_non_wasm() {
        assert_eq!(
            read_kernel_file(b"hello".to_vec()).err(),
            Some(LoadError::NotWasm)
        );
    }
    #[test]
    fn truncated_section_is_an_error() {
        let mut b = module_with(&[("unkernel.initrd", b"CPIO")]);
        b.truncate(b.len() - 2);
        assert_eq!(read_kernel_file(b).err(), Some(LoadError::BadSection));
    }
    #[test]
    fn memory_pages_takes_a_shared_import_and_refuses_memory64() {
        let k = m(r#"(module (import "env" "memory" (memory 151 65536)))"#);
        assert_eq!(memory_pages(&k, 512), Ok(8192));
        assert_eq!(memory_pages(&k, 1024), Ok(16384));
        assert_eq!(memory_pages(&k, 4096), Ok(65536));
        assert_eq!(
            memory_pages(&k, 4097),
            Err(LoadError::MemoryOutOfRange {
                pages: 65552,
                min: 151,
                max: 65536
            })
        );
        assert_eq!(
            memory_pages(&k, 8),
            Err(LoadError::MemoryOutOfRange {
                pages: 128,
                min: 151,
                max: 65536
            })
        );
        assert_eq!(
            memory_pages(
                &m(r#"(module (import "env" "memory" (memory 1 8192 shared)))"#),
                512
            ),
            Ok(8192)
        );
        assert_eq!(
            memory_pages(
                &m(r#"(module (import "env" "memory" (memory 151 65536 shared)))"#),
                8
            ),
            Err(LoadError::MemoryOutOfRange {
                pages: 128,
                min: 151,
                max: 65536
            })
        );
        assert_eq!(
            memory_pages(
                &m(r#"(module (import "env" "memory" (memory i64 1 2)))"#),
                512
            ),
            Err(LoadError::Memory64)
        );
        assert_eq!(
            memory_pages(&m("(module)"), 512),
            Err(LoadError::NoMemoryImport)
        );
    }
    fn kind_of(wat: &str) -> Result<KernelKind, LoadError> {
        kernel_kind(&wat::parse_str(wat).unwrap())
    }
    const START: &str =
        r#"(import "unkernel" "wasm_cpu_start" (func (param i32 i64) (result i32)))"#;
    #[test]
    fn kernel_kind_reads_smp_and_shared_from_the_imports() {
        let k = |smp, shared| {
            Ok(KernelKind {
                smp,
                shared,
                lane: false,
            })
        };
        assert_eq!(
            kind_of(r#"(module (import "env" "memory" (memory 1 2)))"#),
            k(false, false)
        );
        assert_eq!(
            kind_of(&format!(
                r#"(module (import "env" "x" (table 1 funcref)) (import "env" "g" (global i32)) {START} (import "env" "memory" (memory 1 8192 shared)))"#
            )),
            k(true, true)
        );
        assert_eq!(
            kind_of(r#"(module (import "env" "memory" (memory 1 8192 shared)))"#),
            k(false, true)
        );
    }
    #[test]
    fn kernel_kind_reads_the_lane_probe() {
        let probe = r#"(import "unkernel" "wasm_driver_wkcpu_init" (func (result i32)))"#;
        let k = kind_of(&format!(
            r#"(module {probe} (import "env" "memory" (memory 1 8192 shared)))"#
        ));
        assert_eq!(k.map(|k| k.lane), Ok(true));
        // The name alone, as a global, is not the probe.
        let k = kind_of(
            r#"(module (import "unkernel" "wasm_driver_wkcpu_init" (global i32)) (import "env" "memory" (memory 1 2)))"#,
        );
        assert_eq!(k.map(|k| k.lane), Ok(false));
    }
    #[test]
    fn kernel_kind_of_cut_or_bad_bytes_is_an_error() {
        let w = wat::parse_str(format!(
            r#"(module (import "env" "t" (table 1 2 funcref)) {START} (import "env" "memory" (memory 1 8192 shared)))"#
        ))
        .unwrap();
        for n in 0..w.len() {
            let _ = kernel_kind(&w[..n]);
        }
        assert!(kernel_kind(&w[..w.len() - 1]).is_err());
        assert_eq!(kernel_kind(b"hello world"), Err(LoadError::NotWasm));
    }
    /// The banner a snapshot names is looked for in the data only: a custom section, as the
    /// bundle's SMP patch, never counts.
    #[test]
    fn data_holds_reads_the_data_section_only() {
        let k = wat::parse_str(
            r#"(module (import "env" "memory" (memory 1 2))
                 (data (i32.const 64) "Linux version 7 #1 Thu\n"))"#,
        )
        .unwrap();
        assert!(data_holds(&k, b"Linux version 7 #1 Thu"));
        assert!(data_holds(&k, b""));
        assert!(!data_holds(&k, b"Linux version 7 #1 SMP Thu"));
        let mut with_patch = k.clone();
        with_patch.extend(
            &module_with(&[("unkernel.kernel.smp.kwpatch", b"Linux version 7 #1 SMP Thu")])[8..],
        );
        assert!(!data_holds(&with_patch, b"Linux version 7 #1 SMP Thu"));
        assert!(data_holds(&with_patch, b"7 #1 Thu"));
        for n in 0..k.len() {
            let _ = data_holds(&k[..n], b"Linux");
        }
        assert!(!data_holds(b"hello world", b"hello"));
    }
    /// Only the code section counts: the fence's bytes in data are not a fence.
    #[test]
    fn code_may_fence_reads_the_code_section_only() {
        let fenced = wat::parse_str(
            r#"(module (import "env" "memory" (memory 1 2 shared))
                 (func (export "f") atomic.fence))"#,
        )
        .unwrap();
        assert!(code_may_fence(&fenced));
        let bare = wat::parse_str(
            r#"(module (import "env" "memory" (memory 1 2 shared))
                 (func (export "f") nop)
                 (data (i32.const 64) "\fe\03\00"))"#,
        )
        .unwrap();
        assert!(!code_may_fence(&bare));
        let mut with_custom = bare.clone();
        with_custom.extend(&module_with(&[("unkernel.note", b"\xfe\x03\x00")])[8..]);
        assert!(!code_may_fence(&with_custom));
        for n in 0..fenced.len() {
            let _ = code_may_fence(&fenced[..n]);
        }
        assert!(!code_may_fence(b"hello world"));
    }
    #[test]
    fn initrd_fit_rule() {
        const M: u64 = 1 << 20;
        assert!(check_initrd_fits(512 * M, M, 100 * M).is_ok());
        let e = check_initrd_fits(64 * M, 40 * M, 20 * M).unwrap_err();
        assert_eq!(
            e.to_string(),
            "not enough memory for the 40.0 MiB initrd (have 64 MiB, need at least 93 MiB)"
        );
        assert!(check_initrd_fits(64 * M, 80 * M, 20 * M).is_err());
        // An `_end` near u64::MAX saturates.
        let e = check_initrd_fits(64 * M, M, u64::MAX).unwrap_err();
        assert!(
            e.to_string()
                .starts_with("not enough memory for the 1.0 MiB"),
            "{e}"
        );
    }
}
