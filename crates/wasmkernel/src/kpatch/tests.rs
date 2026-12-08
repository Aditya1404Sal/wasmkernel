// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

use super::*;
use std::path::Path;

/// Node's xorshift from test/kpatch.test.ts: the synthetic inputs of the fixtures.
fn rand(n: usize, seed: u32) -> Vec<u8> {
    let mut x = if seed == 0 { 1 } else { seed };
    (0..n)
        .map(|_| {
            x ^= x << 13;
            x ^= x >> 17;
            x ^= x << 5;
            (x & 0xff) as u8
        })
        .collect()
}

fn uleb(mut n: usize) -> Vec<u8> {
    let mut o = Vec::new();
    loop {
        let b = (n & 0x7f) as u8;
        n >>= 7;
        if n == 0 {
            o.push(b);
            return o;
        }
        o.push(b | 0x80);
    }
}

/// A custom section (id 0): name, then payload.
fn custom(name: &str, payload: &[u8]) -> Vec<u8> {
    let mut body = uleb(name.len());
    body.extend_from_slice(name.as_bytes());
    body.extend_from_slice(payload);
    let mut s = vec![0];
    s.extend(uleb(body.len()));
    s.extend(body);
    s
}

fn cat(parts: &[&[u8]]) -> Vec<u8> {
    parts.concat()
}

const HEADER: [u8; 8] = [0, 0x61, 0x73, 0x6d, 1, 0, 0, 0];

fn up() -> Vec<u8> {
    wat::parse_str(include_str!("fixtures/up.wat")).unwrap()
}

fn smp() -> Vec<u8> {
    wat::parse_str(include_str!("fixtures/smp.wat")).unwrap()
}

fn err(r: Result<Vec<u8>, PatchError>) -> String {
    r.unwrap_err().to_string()
}

#[test]
#[ignore = "writes the inputs of kpatch-fixtures.mjs"]
fn write_kpatch_fixture_modules() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("target/kpatch-fixtures");
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("up.wasm"), up()).unwrap();
    std::fs::write(dir.join("smp.wasm"), smp()).unwrap();
}

#[test]
fn a_byte_patch_round_trips_and_refuses_a_wrong_base() {
    let base = rand(200_000, 7);
    let mut target = [
        &base[50_000..90_000],
        &rand(3000, 9),
        &base[0..50_000],
        &base[120_000..],
    ]
    .concat();
    for i in (0..target.len()).step_by(997) {
        target[i] = target[i].wrapping_add(3);
    }
    let patch = include_bytes!("fixtures/bytes.kwpatch");
    assert!(patch.len() < target.len() / 4);
    assert_eq!(apply_kernel_patch(&base, patch).unwrap(), target);
    assert!(err(apply_kernel_patch(&base[1..], patch)).contains("the base is"));
    let mut wrong = base.clone();
    wrong[5] ^= 1;
    assert!(err(apply_kernel_patch(&wrong, patch)).contains("not the one"));
}

struct Bundle {
    base: Vec<u8>,
    target: Vec<u8>,
    initrd: Vec<u8>,
    good: Vec<u8>,
}

fn bundle() -> Bundle {
    let base = cat(&[&HEADER, &custom("kernel", &rand(50_000, 11))]);
    let target = cat(&[&HEADER, &custom("kernel", &rand(60_000, 12))]);
    let initrd = custom("unkernel.initrd", &rand(100, 13));
    let patch = custom(SMP_PATCH_SECTION, include_bytes!("fixtures/bundle.kwpatch"));
    let good = cat(&[&base, &initrd, &patch]);
    Bundle {
        base,
        target,
        initrd,
        good,
    }
}

#[test]
fn a_bundle_patch_gives_the_kernel_and_keeps_the_bundle_sections() {
    let b = bundle();
    assert!(has_smp_patch(&b.good));
    let out = smp_kernel_from_bundle(&b.good).unwrap().unwrap();
    assert_eq!(out, cat(&[&b.target, &b.initrd]));
    // Same length, one byte changed: the base hash.
    let mut changed = b.good.clone();
    changed[HEADER.len() + 20] ^= 1;
    let e = smp_kernel_from_bundle(&changed).unwrap_err().to_string();
    assert!(
        e.contains("the base module is not the one the patch was made for"),
        "{e}"
    );
    // A kernel with one more section: the base length.
    let patch = custom(SMP_PATCH_SECTION, include_bytes!("fixtures/bundle.kwpatch"));
    let longer = cat(&[&b.base, &custom("extra", &rand(10, 14)), &b.initrd, &patch]);
    let e = smp_kernel_from_bundle(&longer).unwrap_err().to_string();
    assert!(
        e.starts_with("kernel patch: the base is ") && e.contains(" bytes, the patch wants "),
        "{e}"
    );
    // A corrupt patch whose result is wrong: the result hash.
    let mut p2 = include_bytes!("fixtures/bundle.kwpatch").to_vec();
    *p2.last_mut().unwrap() ^= 1;
    let bad = cat(&[&b.base, &b.initrd, &custom(SMP_PATCH_SECTION, &p2)]);
    let e = smp_kernel_from_bundle(&bad).unwrap_err().to_string();
    assert!(e.contains("the result does not match"), "{e}");
}

#[test]
fn a_bundle_without_the_section_gives_none() {
    let b = bundle();
    let plain = cat(&[&b.base, &b.initrd]);
    assert!(!has_smp_patch(&plain));
    assert_eq!(smp_kernel_from_bundle(&plain), Ok(None));
    assert_eq!(smp_kernel_from_bundle(b""), Ok(None));
    assert_eq!(smp_kernel_from_bundle(&HEADER), Ok(None));
}

#[test]
fn the_tiny_up_kernel_patched_is_the_tiny_smp_kernel() {
    let (up, smp) = (up(), smp());
    let patch = include_bytes!("fixtures/up-smp.kwpatch");
    assert_eq!(apply_kernel_patch(&up, patch).unwrap(), smp);
    let remapped = include_bytes!("fixtures/up-smp-remap.kwpatch");
    assert_eq!(remapped[4] & 1, 1, "the fixture is a remap patch");
    assert_eq!(apply_kernel_patch(&up, remapped).unwrap(), smp);
}

#[test]
fn a_cut_or_flipped_patch_is_an_error_never_a_panic() {
    let (up, smp) = (up(), smp());
    for patch in [
        &include_bytes!("fixtures/up-smp.kwpatch")[..],
        &include_bytes!("fixtures/up-smp-remap.kwpatch")[..],
    ] {
        for n in 0..patch.len() {
            assert!(apply_kernel_patch(&up, &patch[..n]).is_err(), "prefix {n}");
        }
        for i in 0..patch.len() {
            for flip in [0x01, 0x80, 0xff] {
                let mut p = patch.to_vec();
                p[i] ^= flip;
                // The last control's seek is never used, so a flip there is still the right module.
                if let Ok(out) = apply_kernel_patch(&up, &p) {
                    assert_eq!(out, smp, "byte {i} ^ {flip:#x}");
                }
            }
        }
    }
}

#[test]
fn a_cut_or_flipped_bundle_is_never_a_panic() {
    let b = bundle();
    for n in 0..b.good.len().min(400) {
        let _ = smp_kernel_from_bundle(&b.good[..n]);
        let _ = has_smp_patch(&b.good[..n]);
    }
    for i in 0..b.good.len().min(400) {
        let mut p = b.good.clone();
        p[i] ^= 0xff;
        let _ = smp_kernel_from_bundle(&p);
    }
}

#[test]
fn the_release_bundle_gives_nodes_smp_kernel() {
    let (Some(bundle), Some(kernel)) = (
        std::env::var_os("UNKERNEL_TEST_SMP_BUNDLE"),
        std::env::var_os("UNKERNEL_TEST_SMP_KERNEL"),
    ) else {
        eprintln!("skipped: set UNKERNEL_TEST_SMP_BUNDLE and UNKERNEL_TEST_SMP_KERNEL");
        return;
    };
    let bundle = std::fs::read(bundle).unwrap();
    let want = std::fs::read(kernel).unwrap();
    assert!(has_smp_patch(&bundle));
    assert_eq!(smp_kernel_from_bundle(&bundle).unwrap().unwrap(), want);
}

fn crossing_patch() -> Vec<u8> {
    let mut p = b"KWP1".to_vec();
    p.extend([0, 8, 9]);
    p.extend([0u8; 64]);
    p.extend([
        3, // three controls: add, copy, zigzag seek
        2, 1, 2, 3, 1, 0, 2, 0, 0, // runs: three zeros, three literals, a trailing zero
        3, 3, 1, 2, 3, 1, 0, // extra bytes
        99, 98,
    ]);
    p
}

#[test]
fn runs_cross_control_boundaries_as_in_node() {
    let base = [10u8, 20, 30, 40, 50, 60, 70, 80];
    let patch = crossing_patch();
    assert_eq!(
        apply(&base, &patch, false).unwrap(),
        [10, 20, 99, 40, 51, 62, 98, 73, 80]
    );
    let mut overrun = patch.clone();
    overrun[patch.len() - 4] = 2;
    assert_eq!(
        err(apply(&base, &overrun, false)),
        "kernel patch: corrupt difference bytes"
    );
    assert_eq!(
        err(apply(&base, &patch[..patch.len() - 1], false)),
        "kernel patch: truncated (its difference runs reach into the extra bytes at its end)"
    );
    let mut padded = patch.clone();
    padded.push(0);
    assert_eq!(
        err(apply(&base, &padded, false)),
        "kernel patch: bytes left between its difference runs and its extra bytes (padded?)"
    );
    let mut big = patch.clone();
    big[7 + 64 + 2] = 100; // the first control's copy length
    assert_eq!(
        err(apply(&base, &big, false)),
        "kernel patch: corrupt extra bytes"
    );
}

#[test]
fn remap_rewrites_length_fields_across_127_both_ways() {
    let tail = custom("tail", &[1, 2, 3]);
    let wasm = |padding: usize, callee: usize| {
        let mut body = vec![0, 0x10];
        body.extend(uleb(callee));
        body.extend(vec![0x01; padding]);
        body.push(0x0b);
        let mut code = vec![1];
        code.extend(uleb(body.len()));
        code.extend(body);
        let mut s = vec![10];
        s.extend(uleb(code.len()));
        cat(&[&HEADER, &s, &code, &tail])
    };
    for padding in [121, 123] {
        let (short, long) = (wasm(padding, 0), wasm(padding, 128));
        let map = |funcs: Vec<i32>| remap::Remap::for_funcs(funcs);
        assert_eq!(apply_remap(&short, &map(vec![128])).unwrap(), long);
        assert_eq!(apply_remap(&long, &map(vec![0; 129])).unwrap(), short);
    }
}
