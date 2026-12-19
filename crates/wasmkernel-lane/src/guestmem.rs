// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! A bounds-checked view of the guest's memory, which other CPUs write while the host reads it.

use std::sync::atomic::{AtomicU32, AtomicU64, Ordering};

/// The wasm memory as the lane sees it: physical address `pa` is `base + pa`, valid below `len`.
/// It never forms a reference to guest bytes: other CPUs write them concurrently.
pub(crate) struct GuestView {
    base: *const u8,
    len: u64,
}

impl GuestView {
    /// # Safety
    /// `base..base + len` must stay mapped, readable and writable for the view's life.
    pub(crate) unsafe fn new(base: *const u8, len: u64) -> Self {
        GuestView { base, len }
    }

    pub(crate) fn len(&self) -> u64 {
        self.len
    }

    /// The little-endian word at `pa` by one atomic acquire load, if it is 8-aligned and inside.
    pub(crate) fn load_u64(&self, pa: u64) -> Option<u64> {
        let end = pa.checked_add(8)?;
        if end > self.len || !pa.is_multiple_of(8) {
            return None;
        }
        let p = self.base.wrapping_add(pa as usize).cast::<u64>().cast_mut();
        if !p.is_aligned() {
            return None;
        }
        // SAFETY: an aligned word inside the view, which `new` keeps mapped; the `&AtomicU64` lives
        // for this load only, and an atomic tolerates the other CPUs' concurrent stores.
        let w = unsafe { AtomicU64::from_ptr(p) };
        Some(u64::from_le(w.load(Ordering::Acquire)))
    }

    /// The little-endian word at `pa` by one sequentially consistent load, if 4-aligned and
    /// inside (the interrupt word: the Dekker pair with kicks needs SeqCst).
    pub(crate) fn load_u32(&self, pa: u64) -> Option<u32> {
        let end = pa.checked_add(4)?;
        if end > self.len || !pa.is_multiple_of(4) {
            return None;
        }
        let p = self.base.wrapping_add(pa as usize).cast::<u32>().cast_mut();
        if !p.is_aligned() {
            return None;
        }
        // SAFETY: an aligned word inside the view, which `new` keeps mapped; the `&AtomicU32` lives
        // for this load only, and an atomic tolerates the other CPUs' concurrent stores.
        let w = unsafe { AtomicU32::from_ptr(p) };
        Some(u32::from_le(w.load(Ordering::SeqCst)))
    }

    /// Copies `pa..pa + b.len()` into `b`; false, with `b` untouched, unless all of it lies inside.
    pub(crate) fn load_bytes(&self, pa: u64, b: &mut [u8]) -> bool {
        match pa.checked_add(b.len() as u64) {
            Some(end) if end <= self.len => {}
            _ => return false,
        }
        let src = self.base.wrapping_add(pa as usize);
        // SAFETY: `pa..pa + b.len()` is inside the view, which `new` keeps mapped; `b` is a host
        // buffer, never a reference into the view (the crate forms none).
        unsafe { std::ptr::copy_nonoverlapping(src, b.as_mut_ptr(), b.len()) };
        true
    }

    /// Copies `b` to `pa`; false, with nothing written, unless all of it lies inside.
    pub(crate) fn store_bytes(&self, pa: u64, b: &[u8]) -> bool {
        match pa.checked_add(b.len() as u64) {
            Some(end) if end <= self.len => {}
            _ => return false,
        }
        let dst = self.base.wrapping_add(pa as usize).cast_mut();
        // SAFETY: `pa..pa + b.len()` is inside the view, which `new` keeps mapped and writable; no
        // reference to guest bytes is made (wasmtime's wiggle copies shared memory alike).
        unsafe { std::ptr::copy_nonoverlapping(b.as_ptr(), dst, b.len()) };
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const LEN: usize = 4 * 4096;

    /// A 4 KiB-aligned window of `LEN` bytes in a `Vec<u8>`.
    fn memory() -> (Vec<u8>, *mut u8) {
        let mut buf = vec![0u8; LEN + 4096];
        let p = buf.as_mut_ptr();
        (buf, p.wrapping_add(p.align_offset(4096)))
    }

    #[test]
    fn load_u64_needs_alignment_and_bounds() {
        let (_buf, base) = memory();
        let len = LEN as u64;
        // SAFETY: both words are inside the window and 8-aligned.
        unsafe {
            base.add(8)
                .cast::<u64>()
                .write(0x1122_3344_5566_7788u64.to_le());
            base.add(LEN - 8).cast::<u64>().write(7u64.to_le());
        }
        // SAFETY: the window lives in `_buf` for the whole test.
        let m = unsafe { GuestView::new(base, len) };
        assert_eq!(m.len(), len);
        assert_eq!(m.load_u64(8), Some(0x1122_3344_5566_7788));
        assert_eq!(m.load_u64(len - 8), Some(7));
        assert_eq!(m.load_u64(4), None, "misaligned");
        assert_eq!(m.load_u64(len - 4), None, "crosses the end");
        assert_eq!(m.load_u64(len), None, "at the end");
        assert_eq!(m.load_u64(u64::MAX - 7), None, "wraps");
        assert_eq!(m.load_u64(!7), None);
    }

    #[test]
    fn load_u32_and_load_bytes_need_bounds() {
        let (_buf, base) = memory();
        let len = LEN as u64;
        // SAFETY: the window lives in `_buf` for the whole test.
        let m = unsafe { GuestView::new(base, len) };
        assert!(m.store_bytes(len - 8, &[1, 2, 3, 4, 5, 6, 7, 8]));
        assert_eq!(m.load_u32(len - 4), Some(0x0807_0605));
        assert_eq!(m.load_u32(len - 8), Some(0x0403_0201));
        assert_eq!(m.load_u32(len - 2), None, "misaligned");
        assert_eq!(m.load_u32(len), None, "at the end");
        assert_eq!(m.load_u32(u64::MAX - 3), None, "wraps");
        let mut b = [0u8; 6];
        assert!(m.load_bytes(len - 6, &mut b));
        assert_eq!(b, [3, 4, 5, 6, 7, 8]);
        let mut big = [0xeeu8; 7];
        assert!(!m.load_bytes(len - 6, &mut big), "one byte past the end");
        assert_eq!(big, [0xee; 7], "nothing read");
        assert!(!m.load_bytes(u64::MAX, &mut b));
        assert!(m.load_bytes(len, &mut []));
    }

    #[test]
    fn store_bytes_needs_bounds() {
        let (_buf, base) = memory();
        let len = LEN as u64;
        // SAFETY: the window lives in `_buf` for the whole test.
        let m = unsafe { GuestView::new(base, len) };
        assert!(m.store_bytes(len - 4, &[1, 2, 3, 4]));
        assert_eq!(
            m.load_u64(len - 8),
            Some(u64::from_le_bytes([0, 0, 0, 0, 1, 2, 3, 4]))
        );
        assert!(!m.store_bytes(len - 4, &[9; 5]), "one byte past the end");
        assert_eq!(
            m.load_u64(len - 8),
            Some(u64::from_le_bytes([0, 0, 0, 0, 1, 2, 3, 4]))
        );
        assert!(!m.store_bytes(u64::MAX, &[9]), "wraps");
        assert!(!m.store_bytes(len, &[9]));
        assert!(
            m.store_bytes(len, &[]),
            "an empty copy at the end is inside"
        );
        assert!(m.store_bytes(3, &[0xaa; 9]));
        assert_eq!(m.load_u64(0), Some(0xaaaa_aaaa_aa00_0000));
        assert_eq!(m.load_u64(8), Some(0x0000_0000_aaaa_aaaa));
    }
}
