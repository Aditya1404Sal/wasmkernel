// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The wasm-aware half of a kernel patch (js/core/kremap.ts): renumber the base module's
//! function, global and type indices in its code to the target's numbering, so the byte diff
//! after it sees equal bytes where both kernels call the same function.

use super::{PatchError, Reader, fail};

/// Index maps from the base's numbering to the target's (an entry for every base index).
pub(super) struct Remap {
    funcs: Vec<i32>,
    globals: Vec<i32>,
    types: Vec<i32>,
    /// Data addresses: (base start, base end, delta) ranges, sorted.
    data: Vec<(u64, u64, i64)>,
}

#[cfg(test)]
impl Remap {
    /// A map of function indices only.
    pub(super) fn for_funcs(funcs: Vec<i32>) -> Self {
        Remap {
            funcs,
            globals: vec![],
            types: vec![],
            data: vec![],
        }
    }
}

/// Read the tables written by kwremap.mjs encodeRemap(): each map as a count and zigzag deltas from i.
pub(super) fn decode_remap(r: &mut Reader) -> Result<Remap, PatchError> {
    fn map(r: &mut Reader) -> Result<Vec<i32>, PatchError> {
        let n = r.uleb()?;
        let mut m = Vec::new();
        let mut prev = -1i64;
        for _ in 0..n {
            prev = prev.wrapping_add(1).wrapping_add(r.zig()?);
            m.push(prev as i32);
        }
        Ok(m)
    }
    let (funcs, globals, types) = (map(r)?, map(r)?, map(r)?);
    let nd = r.uleb()?;
    let mut data = Vec::new();
    let mut at = 0u64;
    for _ in 0..nd {
        at = at.saturating_add(r.uleb()?);
        let start = at;
        at = at.saturating_add(r.uleb()?);
        data.push((start, at, r.zig()?));
    }
    Ok(Remap {
        funcs,
        globals,
        types,
        data,
    })
}

fn truncated<T>() -> Result<T, PatchError> {
    fail("kremap: truncated module")
}

/// A section's boundaries.
pub(super) struct Section {
    pub id: u8,
    pub start: usize,
    pub payload: usize,
    pub end: usize,
}

/// Section boundaries of a module; a section running past the end is an error.
pub(super) fn module_sections(w: &[u8]) -> Result<Vec<Section>, PatchError> {
    let mut p = 8;
    let mut out = Vec::new();
    while p < w.len() {
        let start = p;
        let id = w[p];
        p += 1;
        let mut c = Cur { w, p, end: w.len() };
        let size = c.uleb()?;
        p = c.p;
        let end = usize::try_from(size)
            .ok()
            .and_then(|s| p.checked_add(s))
            .filter(|&e| e <= w.len());
        let Some(end) = end else {
            return fail("kernel bundle: bad section");
        };
        out.push(Section {
            id,
            start,
            payload: p,
            end,
        });
        p = end;
    }
    Ok(out)
}

/// A cursor over `w` that never reads past `end`.
struct Cur<'a> {
    w: &'a [u8],
    p: usize,
    end: usize,
}

impl Cur<'_> {
    fn u8(&mut self) -> Result<u8, PatchError> {
        if self.p >= self.end {
            return truncated();
        }
        self.p += 1;
        Ok(self.w[self.p - 1])
    }

    fn skip(&mut self, n: u64) -> Result<(), PatchError> {
        match usize::try_from(n).ok().and_then(|n| self.p.checked_add(n)) {
            Some(p) if p <= self.end => {
                self.p = p;
                Ok(())
            }
            _ => truncated(),
        }
    }

    fn uleb(&mut self) -> Result<u64, PatchError> {
        let mut v = 0u64;
        let mut shift = 0u32;
        loop {
            let c = self.u8()?;
            let bits = u64::from(c & 0x7f);
            if shift >= 64 || (shift > 0 && bits >> (64 - shift) != 0) {
                return fail("kremap: bad LEB128");
            }
            v |= bits << shift;
            shift += 7;
            if c & 0x80 == 0 {
                return Ok(v);
            }
        }
    }

    /// A signed LEB128 of at most 10 bytes (64 bits).
    fn sleb(&mut self) -> Result<i64, PatchError> {
        let mut v = 0i128;
        let mut shift = 0u32;
        loop {
            let c = self.u8()?;
            if shift >= 70 {
                return fail("kremap: bad LEB128");
            }
            v |= i128::from(c & 0x7f) << shift;
            shift += 7;
            if c & 0x80 == 0 {
                if c & 0x40 != 0 {
                    v -= 1i128 << shift;
                }
                return i64::try_from(v).or_else(|_| fail("kremap: bad LEB128"));
            }
        }
    }
}

/// The kinds of immediates walk_body() reports.
#[derive(Clone, Copy, PartialEq)]
pub(super) enum ImmKind {
    Func,
    Global,
    Type,
    Blocktype,
    Const32,
    Const64,
    Offset,
}

/// Walk one function body's instructions, calling `imm(kind, value, start, end)` for each index or address immediate.
pub(super) fn walk_body(
    w: &[u8],
    p: usize,
    end: usize,
    mut imm: impl FnMut(ImmKind, i64, usize, usize),
) -> Result<(), PatchError> {
    let mut c = Cur { w, p, end };
    let nl = c.uleb()?; // local declarations
    for _ in 0..nl {
        c.uleb()?;
        c.u8()?;
    }
    fn memarg(
        c: &mut Cur,
        imm: &mut impl FnMut(ImmKind, i64, usize, usize),
    ) -> Result<(), PatchError> {
        let a = c.uleb()?;
        if a & 0x40 != 0 {
            c.uleb()?; // memory index (multi-memory)
        }
        let s = c.p;
        let o = c.uleb()?;
        imm(ImmKind::Offset, o.min(i64::MAX as u64) as i64, s, c.p);
        Ok(())
    }
    while c.p < end {
        let op = c.u8()?;
        if op <= 0x01
            || op == 0x05
            || op == 0x0b
            || op == 0x0f
            || op == 0x1a
            || op == 0x1b
            || (0x45..=0xc4).contains(&op)
            || op == 0xd1
        {
            continue;
        }
        match op {
            0x02..=0x04 => {
                let b = *w
                    .get(c.p)
                    .filter(|_| c.p < end)
                    .ok_or(())
                    .or_else(|_| truncated())?;
                if b == 0x40 || (0x6f..=0x7f).contains(&b) {
                    c.p += 1;
                } else {
                    let s = c.p;
                    let t = c.sleb()?;
                    imm(ImmKind::Blocktype, t, s, c.p);
                }
            }
            0x0c | 0x0d | 0x20 | 0x21 | 0x22 | 0x25 | 0x26 => {
                c.uleb()?;
            }
            0x0e => {
                let n = c.uleb()?;
                for _ in 0..=n {
                    c.uleb()?;
                }
            }
            0x10 | 0x12 | 0xd2 => {
                let s = c.p;
                let f = c.uleb()?;
                imm(ImmKind::Func, f.min(i64::MAX as u64) as i64, s, c.p);
            }
            0x11 | 0x13 => {
                let s = c.p;
                let t = c.uleb()?;
                imm(ImmKind::Type, t.min(i64::MAX as u64) as i64, s, c.p);
                c.uleb()?;
            }
            0x1c => {
                let n = c.uleb()?;
                c.skip(n)?;
            }
            0x23 | 0x24 => {
                let s = c.p;
                let g = c.uleb()?;
                imm(ImmKind::Global, g.min(i64::MAX as u64) as i64, s, c.p);
            }
            0x3f | 0x40 => {
                c.uleb()?;
            }
            0x41 | 0x42 => {
                let s = c.p;
                let v = c.sleb()?;
                imm(
                    if op == 0x41 {
                        ImmKind::Const32
                    } else {
                        ImmKind::Const64
                    },
                    v,
                    s,
                    c.p,
                );
            }
            0x43 => c.skip(4)?,
            0x44 => c.skip(8)?,
            0xd0 => c.skip(1)?,
            0xfc => {
                let sub = c.uleb()?;
                if sub <= 7 {
                    continue;
                }
                if matches!(sub, 9 | 11 | 13 | 15 | 16 | 17) {
                    c.uleb()?;
                } else if matches!(sub, 8 | 10 | 12 | 14) {
                    c.uleb()?;
                    c.uleb()?;
                } else {
                    return fail(format!("kremap: unknown opcode 0xfc {sub}"));
                }
            }
            0xfe => {
                let sub = c.uleb()?;
                if sub == 3 {
                    c.skip(1)?;
                } else {
                    memarg(&mut c, &mut imm)?;
                }
            }
            0x28..=0x3e => memarg(&mut c, &mut imm)?,
            _ => return fail(format!("kremap: unknown opcode 0x{op:x} at {}", c.p - 1)),
        }
    }
    Ok(())
}

/// v moved by the data range that holds it, or v.
pub(super) fn map_data(data: &[(u64, u64, i64)], v: i64) -> i64 {
    let (mut lo, mut hi) = (0i64, data.len() as i64 - 1);
    while lo <= hi {
        let mid = (lo + hi) >> 1;
        let (start, end, delta) = data[mid as usize];
        if (v as u64) < start {
            hi = mid - 1;
        } else if (v as u64) >= end {
            lo = mid + 1;
        } else {
            return v.wrapping_add(delta);
        }
    }
    v
}

#[derive(Default)]
struct Out(Vec<u8>);

impl Out {
    fn uleb(&mut self, mut v: u64) {
        loop {
            let b = (v & 0x7f) as u8;
            v >>= 7;
            if v == 0 {
                self.0.push(b);
                return;
            }
            self.0.push(b | 0x80);
        }
    }

    fn sleb(&mut self, mut v: i64) {
        loop {
            let b = (v & 0x7f) as u8;
            v >>= 7;
            if (v == 0 && b & 0x40 == 0) || (v == -1 && b & 0x40 != 0) {
                self.0.push(b);
                return;
            }
            self.0.push(b | 0x80);
        }
    }
}

/// The base module with its code section's indices (and data addresses) renumbered.
pub(super) fn apply_remap(base: &[u8], m: &Remap) -> Result<Vec<u8>, PatchError> {
    let secs = module_sections(base)?;
    let Some(code) = secs.iter().find(|s| s.id == 10) else {
        return Ok(base.to_vec());
    };
    let mut c = Cur {
        w: base,
        p: code.payload,
        end: code.end,
    };
    let n = c.uleb()?;
    let mut body = Out::default();
    body.uleb(n);
    let mut f = Out::default();
    let has_data = !m.data.is_empty();
    let map = |t: &[i32], v: i64| match usize::try_from(v).ok().and_then(|v| t.get(v)) {
        Some(&nv) => i64::from(nv as u32),
        None => v,
    };
    for _ in 0..n {
        let size = c.uleb()?;
        let start = c.p;
        let end = usize::try_from(size)
            .ok()
            .and_then(|s| start.checked_add(s))
            .filter(|&e| e <= code.end);
        let Some(end) = end else {
            return truncated();
        };
        f.0.clear();
        let mut last = start;
        walk_body(base, start, end, |kind, v, s, e| {
            let nv = match kind {
                ImmKind::Func => map(&m.funcs, v),
                ImmKind::Global => map(&m.globals, v),
                ImmKind::Type | ImmKind::Blocktype => {
                    if v < 0 {
                        return;
                    }
                    map(&m.types, v)
                }
                ImmKind::Offset => {
                    if !has_data {
                        return;
                    }
                    map_data(&m.data, v)
                }
                ImmKind::Const32 | ImmKind::Const64 => {
                    if !has_data || v <= 0 || v > 0xffff_ffff {
                        return;
                    }
                    map_data(&m.data, v)
                }
            };
            if nv == v {
                return;
            }
            f.0.extend_from_slice(&base[last..s]);
            if matches!(
                kind,
                ImmKind::Const32 | ImmKind::Const64 | ImmKind::Blocktype
            ) {
                f.sleb(nv);
            } else {
                f.uleb(nv as u64);
            }
            last = e;
        })?;
        f.0.extend_from_slice(&base[last..end]);
        body.uleb(f.0.len() as u64);
        body.0.extend_from_slice(&f.0);
        c.p = end;
    }
    let mut out = Out::default();
    out.0.extend_from_slice(&base[..code.start]);
    out.uleb(10);
    out.uleb(body.0.len() as u64);
    out.0.extend_from_slice(&body.0);
    out.0.extend_from_slice(&base[code.end..]);
    Ok(out.0)
}
