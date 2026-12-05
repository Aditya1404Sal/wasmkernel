// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Apply a kernel patch (KWP1, made by kernel/tools/kwdiff.mjs): how one bundle ships the UP and
//! the SMP kernel. A port of js/core/kpatch.ts; every error text is Node's.

mod remap;

use remap::{apply_remap, decode_remap, module_sections};
use sha2::{Digest, Sha256};
use std::fmt;

/// The custom section of a bundle with the patch from its kernel to the SMP kernel.
pub(crate) const SMP_PATCH_SECTION: &str = "unkernel.kernel.smp.kwpatch";

const BUNDLE_PREFIX: &str = "unkernel.";

/// A wasm32 module cannot be larger, so no patch makes a larger target.
const MAX_TARGET: u64 = 1 << 32;

#[derive(Debug, PartialEq)]
pub(crate) struct PatchError(pub String);

impl fmt::Display for PatchError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for PatchError {}

pub(super) fn fail<T>(text: impl Into<String>) -> Result<T, PatchError> {
    Err(PatchError(text.into()))
}

fn truncated<T>() -> Result<T, PatchError> {
    fail("kernel patch: truncated")
}

/// The patch's bytes, read front to back; every read is bounds-checked.
pub(super) struct Reader<'a> {
    pub p: usize,
    u8: &'a [u8],
}

impl<'a> Reader<'a> {
    fn new(u8: &'a [u8]) -> Self {
        Reader { p: 0, u8 }
    }

    pub(super) fn uleb(&mut self) -> Result<u64, PatchError> {
        let mut v = 0u64;
        let mut shift = 0u32;
        loop {
            let Some(&c) = self.u8.get(self.p) else {
                return truncated();
            };
            self.p += 1;
            let bits = u64::from(c & 0x7f);
            // A value past 64 bits is no length of anything.
            if shift >= 64 || (shift > 0 && bits >> (64 - shift) != 0) {
                return truncated();
            }
            v |= bits << shift;
            shift += 7;
            if c & 0x80 == 0 {
                return Ok(v);
            }
        }
    }

    pub(super) fn zig(&mut self) -> Result<i64, PatchError> {
        let v = i128::from(self.uleb()?);
        let z = if v % 2 == 1 { -(v + 1) / 2 } else { v / 2 };
        Ok(z as i64)
    }

    fn take(&mut self, n: u64) -> Result<&'a [u8], PatchError> {
        let end = usize::try_from(n).ok().and_then(|n| self.p.checked_add(n));
        match end {
            Some(end) if end <= self.u8.len() => {
                let r = &self.u8[self.p..end];
                self.p = end;
                Ok(r)
            }
            _ => truncated(),
        }
    }
}

struct Header {
    remap: bool,
    base_length: u64,
    target_length: u64,
    base_sha256: [u8; 32],
    target_sha256: [u8; 32],
}

fn header(r: &mut Reader) -> Result<Header, PatchError> {
    if r.take(4)? != b"KWP1" {
        return fail("kernel patch: not a KWP1 patch");
    }
    let flags = r.uleb()?;
    let base_length = r.uleb()?;
    let target_length = r.uleb()?;
    let base_sha256 = r.take(32)?.try_into().unwrap();
    let target_sha256 = r.take(32)?.try_into().unwrap();
    Ok(Header {
        remap: flags & 1 != 0,
        base_length,
        target_length,
        base_sha256,
        target_sha256,
    })
}

fn sha256(b: &[u8]) -> [u8; 32] {
    Sha256::digest(b).into()
}

/// The target module's bytes from the base module's and the patch; both SHA-256 hashes are checked.
pub(crate) fn apply_kernel_patch(base: &[u8], patch: &[u8]) -> Result<Vec<u8>, PatchError> {
    let mut r = Reader::new(patch);
    let h = header(&mut r)?;
    if base.len() as u64 != h.base_length {
        return fail(format!(
            "kernel patch: the base is {} bytes, the patch wants {}",
            base.len(),
            h.base_length
        ));
    }
    if sha256(base) != h.base_sha256 {
        return fail("kernel patch: the base module is not the one the patch was made for");
    }
    let remapped;
    let src: &[u8] = if h.remap {
        remapped = apply_remap(base, &decode_remap(&mut r)?)?;
        &remapped
    } else {
        base
    };
    let n = r.uleb()?;
    let mut ctrl: Vec<(u64, u64, i64)> = Vec::new();
    for _ in 0..n {
        ctrl.push((r.uleb()?, r.uleb()?, r.zig()?));
    }
    // The controls must add up to the target before anything is allocated for it.
    let mut add_total = 0u64;
    let mut total = 0u64;
    for &(add, copy, _) in &ctrl {
        let sums = (
            add_total.checked_add(add),
            total.checked_add(add).and_then(|t| t.checked_add(copy)),
        );
        let (Some(a), Some(t)) = sums else {
            return fail("kernel patch: corrupt control");
        };
        (add_total, total) = (a, t);
    }
    if total > h.target_length || h.target_length > MAX_TARGET {
        return fail("kernel patch: corrupt control");
    }
    if total < h.target_length {
        return fail("kernel patch: short output");
    }
    let mut diff = vec![0u8; add_total as usize];
    let mut i = 0u64;
    while i < add_total {
        i = i.saturating_add(r.uleb()?); // zeros
        let lit = r.uleb()?;
        if i.saturating_add(lit) > add_total {
            return fail("kernel patch: corrupt difference bytes");
        }
        let bytes = r.take(lit)?;
        diff[i as usize..i as usize + bytes.len()].copy_from_slice(bytes);
        i += lit;
    }
    let extra = &patch[r.p..];
    let mut out = vec![0u8; h.target_length as usize];
    let (mut o, mut op, mut dp, mut ep) = (0usize, 0i128, 0usize, 0usize);
    for &(add, copy, seek) in &ctrl {
        let (add, copy) = (add as usize, copy as usize);
        if o + add + copy > out.len() || op < 0 || op + add as i128 > src.len() as i128 {
            return fail("kernel patch: corrupt control");
        }
        let s = &src[op as usize..op as usize + add];
        for (k, (d, s)) in out[o..o + add].iter_mut().zip(s).enumerate() {
            *d = s.wrapping_add(diff[dp + k]);
        }
        o += add;
        op += add as i128;
        dp += add;
        // Short extra bytes leave zeros, as in Node; the result hash then refuses them.
        let from = extra.get(ep..).unwrap_or_default();
        let have = from.len().min(copy);
        out[o..o + have].copy_from_slice(&from[..have]);
        o += copy;
        ep += copy;
        op += i128::from(seek);
    }
    if o != out.len() {
        return fail("kernel patch: short output");
    }
    if sha256(&out) != h.target_sha256 {
        return fail("kernel patch: the result does not match the patch's hash");
    }
    Ok(out)
}

/// The custom section's name and where its data starts.
fn custom_name(w: &[u8], payload: usize, end: usize) -> Result<(String, usize), PatchError> {
    let bad = || fail("kernel bundle: bad custom section");
    let mut p = payload;
    let mut n = 0u64;
    let mut shift = 0u32;
    loop {
        let Some(&c) = w.get(p).filter(|_| p < end) else {
            return bad();
        };
        p += 1;
        if shift >= 63 {
            return bad();
        }
        n |= u64::from(c & 0x7f) << shift;
        shift += 7;
        if c & 0x80 == 0 {
            break;
        }
    }
    let Some(data) = usize::try_from(n)
        .ok()
        .and_then(|n| p.checked_add(n))
        .filter(|&d| d <= end)
    else {
        return bad();
    };
    Ok((w[p..data].iter().map(|&b| char::from(b)).collect(), data))
}

/// The kernel sections (all but `unkernel.*`) patched, then the bundle's other `unkernel.*` sections; None without a patch.
pub(crate) fn smp_kernel_from_bundle(bundle: &[u8]) -> Result<Option<Vec<u8>>, PatchError> {
    let mut patch = None;
    let mut kernel: Vec<&[u8]> = vec![&bundle[..bundle.len().min(8)]];
    let mut extra: Vec<&[u8]> = Vec::new();
    for s in module_sections(bundle)? {
        if s.id == 0 {
            let (name, data) = custom_name(bundle, s.payload, s.end)?;
            if name == SMP_PATCH_SECTION {
                patch = Some(&bundle[data..s.end]);
                continue;
            }
            if name.starts_with(BUNDLE_PREFIX) {
                extra.push(&bundle[s.start..s.end]);
                continue;
            }
        }
        kernel.push(&bundle[s.start..s.end]);
    }
    let Some(patch) = patch else {
        return Ok(None);
    };
    let mut smp = apply_kernel_patch(&kernel.concat(), patch)?;
    for e in extra {
        smp.extend_from_slice(e);
    }
    Ok(Some(smp))
}

pub(crate) fn has_smp_patch(bundle: &[u8]) -> bool {
    let Ok(secs) = module_sections(bundle) else {
        return false;
    };
    secs.iter().any(|s| {
        s.id == 0
            && custom_name(bundle, s.payload, s.end).is_ok_and(|(n, _)| n == SMP_PATCH_SECTION)
    })
}

#[cfg(test)]
mod tests;
