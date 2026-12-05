// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! A bounds-checked view of the guest's linear memory: every access that leaves it is a `Fault`.
//! The kernel's memory is a `Ram`: its own, or one that every CPU's Store shares.

use std::cell::UnsafeCell;
use std::marker::PhantomData;
use std::slice;
use std::sync::atomic::{AtomicU32, Ordering};

use wasmtime::{Extern, Memory, SharedMemory, StoreContextMut};

/// WASI errno for a bad guest pointer.
pub(crate) const EFAULT: i32 = 21;

#[derive(Debug, PartialEq)]
pub(crate) struct Fault;

/// A raw view, so that the bytes an import does not touch stay free for other CPUs to write.
pub(crate) struct GuestMem<'a> {
    base: *mut u8,
    len: usize,
    _life: PhantomData<&'a mut [u8]>,
}

impl<'a> GuestMem<'a> {
    pub(crate) fn new(bytes: &'a mut [u8]) -> Self {
        Self {
            base: bytes.as_mut_ptr(),
            len: bytes.len(),
            _life: PhantomData,
        }
    }
    /// SAFETY contract: `base..base+len` stays mapped for 'a, and bytes an import gets are not
    /// written by another thread meanwhile (the kernel protocol; the second known gap).
    pub(crate) unsafe fn from_raw(base: *mut u8, len: usize) -> Self {
        Self {
            base,
            len,
            _life: PhantomData,
        }
    }
    pub(crate) fn len(&self) -> u64 {
        self.len as u64
    }
    fn range(&self, addr: u64, len: u64) -> Result<std::ops::Range<usize>, Fault> {
        let end = addr.checked_add(len).ok_or(Fault)?;
        if end > self.len() {
            return Err(Fault);
        }
        Ok(addr as usize..end as usize)
    }
    pub(crate) fn get(&self, addr: u64, len: u64) -> Result<&[u8], Fault> {
        let r = self.range(addr, len)?;
        // SAFETY: `r` lies inside the view, which `new` or `from_raw` made valid for 'a.
        Ok(unsafe { slice::from_raw_parts(self.base.add(r.start), r.len()) })
    }
    pub(crate) fn get_mut(&mut self, addr: u64, len: u64) -> Result<&mut [u8], Fault> {
        let r = self.range(addr, len)?;
        // SAFETY: as in `get`; `&mut self` keeps this the view's only slice.
        Ok(unsafe { slice::from_raw_parts_mut(self.base.add(r.start), r.len()) })
    }
    /// The word at `addr` for atomic use: a `Fault` unless it is inside and 4-aligned.
    fn word(&self, addr: u64) -> Result<&AtomicU32, Fault> {
        let r = self.range(addr, 4)?;
        let p = self.base.wrapping_add(r.start).cast::<u32>();
        if !addr.is_multiple_of(4) || !p.is_aligned() {
            return Err(Fault);
        }
        // SAFETY: an aligned word inside the view; the guest and the host write interrupt words
        // only with atomics.
        Ok(unsafe { AtomicU32::from_ptr(p) })
    }
    #[allow(dead_code)] // used by CPU 0's idle check for IPIs (Task 7)
    pub(crate) fn load_u32(&self, addr: u64) -> Result<u32, Fault> {
        Ok(u32::from_le(self.word(addr)?.load(Ordering::SeqCst)))
    }
    /// Sets `bits` atomically; returns the old value.
    pub(crate) fn or_u32(&self, addr: u64, bits: u32) -> Result<u32, Fault> {
        let w = self.word(addr)?;
        Ok(u32::from_le(w.fetch_or(bits.to_le(), Ordering::SeqCst)))
    }
    /// Keeps only `bits` atomically; returns the old value.
    pub(crate) fn and_u32(&self, addr: u64, bits: u32) -> Result<u32, Fault> {
        let w = self.word(addr)?;
        Ok(u32::from_le(w.fetch_and(bits.to_le(), Ordering::SeqCst)))
    }
    pub(crate) fn read_u32(&self, addr: u64) -> Result<u32, Fault> {
        Ok(u32::from_le_bytes(self.get(addr, 4)?.try_into().unwrap()))
    }
    pub(crate) fn read_u64(&self, addr: u64) -> Result<u64, Fault> {
        Ok(u64::from_le_bytes(self.get(addr, 8)?.try_into().unwrap()))
    }
    pub(crate) fn write_u32(&mut self, addr: u64, v: u32) -> Result<(), Fault> {
        self.get_mut(addr, 4)?.copy_from_slice(&v.to_le_bytes());
        Ok(())
    }
    pub(crate) fn write_u64(&mut self, addr: u64, v: u64) -> Result<(), Fault> {
        self.get_mut(addr, 8)?.copy_from_slice(&v.to_le_bytes());
        Ok(())
    }
}

/// The kernel's memory: a plain one for a kernel of one CPU, or a shared one.
#[derive(Clone)]
pub(crate) enum Ram {
    Plain(Memory),
    #[allow(dead_code)] // made by the machine for a shared-memory kernel (Task 5)
    Shared(SharedMemory),
}

impl Ram {
    /// What a linker defines as `env.memory`.
    pub(crate) fn to_extern(&self) -> Extern {
        match self {
            Ram::Plain(m) => Extern::Memory(*m),
            Ram::Shared(m) => Extern::SharedMemory(m.clone()),
        }
    }
    #[allow(dead_code)] // used by the SMP imports and the IPI wait (Tasks 5 to 7)
    pub(crate) fn shared(&self) -> Option<&SharedMemory> {
        match self {
            Ram::Plain(_) => None,
            Ram::Shared(m) => Some(m),
        }
    }
    /// A view for one import or host call; it borrows `store`, so a Store has one at a time.
    pub(crate) fn view<'a, T: 'static>(
        &'a self,
        store: impl Into<StoreContextMut<'a, T>>,
    ) -> GuestMem<'a> {
        match self {
            Ram::Plain(m) => GuestMem::new(m.data_mut(store)),
            Ram::Shared(m) => {
                let bytes = m.data();
                // SAFETY: `self` keeps the memory, which never moves, for 'a; other CPUs keep
                // off the bytes a host call works on (the kernel protocol; the second known gap).
                unsafe { GuestMem::from_raw(UnsafeCell::raw_get(bytes.as_ptr()), bytes.len()) }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use std::sync::{Arc, Barrier};
    use std::thread;

    use wasmtime::{Engine, MemoryType, SharedMemory, Store};

    use super::*;
    #[test]
    fn reads_and_writes_little_endian() {
        let mut b = vec![0u8; 64];
        let mut m = GuestMem::new(&mut b);
        m.write_u32(8, 0x11223344).unwrap();
        m.write_u64(16, 0x0102030405060708).unwrap();
        assert_eq!(m.read_u32(8), Ok(0x11223344));
        assert_eq!(m.read_u64(16), Ok(0x0102030405060708));
        assert_eq!(m.get(8, 4).unwrap(), &[0x44, 0x33, 0x22, 0x11]);
    }
    #[test]
    fn out_of_range_is_a_fault_not_a_panic() {
        let mut b = vec![0u8; 64];
        let mut m = GuestMem::new(&mut b);
        assert_eq!(m.read_u32(61), Err(Fault));
        assert_eq!(m.read_u64(64), Err(Fault));
        assert_eq!(m.get(0, 65).err(), Some(Fault));
        assert_eq!(m.get(u64::MAX, 2).err(), Some(Fault));
        assert_eq!(m.get_mut(60, u64::MAX).err(), Some(Fault));
        assert!(m.get(64, 0).is_ok());
    }

    const PAGE: u64 = 65536;

    fn shared_engine() -> Engine {
        let mut cfg = crate::engine::config();
        cfg.wasm_threads(true).shared_memory(true);
        Engine::new(&cfg).unwrap()
    }

    fn one_shared_page(engine: &Engine) -> Ram {
        Ram::Shared(SharedMemory::new(engine, MemoryType::shared(1, 1)).unwrap())
    }

    #[test]
    fn a_shared_memory_view_reads_and_writes_as_a_plain_one() {
        let engine = shared_engine();
        let ram = one_shared_page(&engine);
        let mut store = Store::new(&engine, ());
        let mut m = ram.view(&mut store);
        assert_eq!(m.len(), PAGE);
        m.write_u32(8, 0x11223344).unwrap();
        m.write_u64(16, 0x0102030405060708).unwrap();
        assert_eq!(m.read_u32(8), Ok(0x11223344));
        assert_eq!(m.read_u64(16), Ok(0x0102030405060708));
        assert_eq!(m.get(8, 4).unwrap(), &[0x44, 0x33, 0x22, 0x11]);
        m.get_mut(PAGE - 2, 2).unwrap().copy_from_slice(&[7, 9]);
        assert_eq!(m.get(PAGE - 2, 2).unwrap(), &[7, 9]);
        assert_eq!(m.read_u32(PAGE - 3), Err(Fault));
        assert_eq!(m.read_u64(PAGE), Err(Fault));
        assert_eq!(m.get(0, PAGE + 1).err(), Some(Fault));
        assert_eq!(m.get(u64::MAX, 2).err(), Some(Fault));
        assert_eq!(m.get_mut(PAGE - 4, u64::MAX).err(), Some(Fault));
        assert!(m.get(PAGE, 0).is_ok());
        // The bytes are the memory's own: a view of another handle to it sees them.
        let again = Ram::Shared(ram.shared().unwrap().clone());
        let mut other = Store::new(&engine, ());
        assert_eq!(again.view(&mut other).read_u32(8), Ok(0x11223344));
    }

    #[test]
    fn or_and_and_never_lose_another_threads_bits() {
        const AT: u64 = 64;
        const ROUNDS: u32 = 100_000;
        let engine = shared_engine();
        let ram = one_shared_page(&engine);
        let start = Arc::new(Barrier::new(5));
        let mut threads = Vec::new();
        for i in 0..4 {
            let (engine, ram, start) = (engine.clone(), ram.clone(), start.clone());
            threads.push(thread::spawn(move || {
                let mut store = Store::new(&engine, ());
                let m = ram.view(&mut store);
                let bit = 1u32 << i;
                start.wait();
                for _ in 0..ROUNDS {
                    let before = m.or_u32(AT, bit).unwrap();
                    assert_eq!(before & bit, 0, "thread {i}: its bit was set before its or");
                    assert_ne!(
                        m.load_u32(AT).unwrap() & bit,
                        0,
                        "thread {i}: its or was lost"
                    );
                    let before = m.and_u32(AT, !bit).unwrap();
                    assert_ne!(before & bit, 0, "thread {i}: its bit went before its and");
                }
            }));
        }
        let (e, r, s) = (engine.clone(), ram.clone(), start.clone());
        threads.push(thread::spawn(move || {
            let mut store = Store::new(&e, ());
            let m = r.view(&mut store);
            s.wait();
            m.or_u32(AT, 1 << 24).unwrap();
        }));
        for t in threads {
            t.join().unwrap();
        }
        let mut store = Store::new(&engine, ());
        assert_eq!(ram.view(&mut store).load_u32(AT), Ok(1 << 24));
    }

    #[test]
    fn atomic_ops_on_an_unaligned_or_out_of_range_address_fault() {
        let engine = shared_engine();
        let ram = one_shared_page(&engine);
        let mut store = Store::new(&engine, ());
        let m = ram.view(&mut store);
        let unaligned = [1, 2, 3, 4094, PAGE - 2];
        let outside = [PAGE, PAGE + 4, u64::MAX - 3, u64::MAX];
        for at in unaligned.into_iter().chain(outside) {
            assert_eq!(m.load_u32(at), Err(Fault), "{at}");
            assert_eq!(m.or_u32(at, 1), Err(Fault), "{at}");
            assert_eq!(m.and_u32(at, 0), Err(Fault), "{at}");
        }
        // Nothing was written; the last word is still in range.
        assert_eq!(m.or_u32(PAGE - 4, 0x10), Ok(0));
        assert_eq!(m.and_u32(PAGE - 4, !0), Ok(0x10));
        assert_eq!(m.load_u32(PAGE - 4), Ok(0x10));
        assert!(m.get(0, PAGE - 4).unwrap().iter().all(|&b| b == 0));
        // A view with no bytes faults on every word.
        let empty = GuestMem::new(Default::default());
        assert_eq!(empty.load_u32(0), Err(Fault));
    }
}
