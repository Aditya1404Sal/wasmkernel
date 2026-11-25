// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! A bounds-checked view of the guest's linear memory: every access that leaves it is a `Fault`.

/// WASI errno for a bad guest pointer.
pub(crate) const EFAULT: i32 = 21;

#[derive(Debug, PartialEq)]
pub(crate) struct Fault;

pub(crate) struct GuestMem<'a>(&'a mut [u8]);

impl<'a> GuestMem<'a> {
    pub(crate) fn new(bytes: &'a mut [u8]) -> Self {
        Self(bytes)
    }
    pub(crate) fn len(&self) -> u64 {
        self.0.len() as u64
    }
    fn range(&self, addr: u64, len: u64) -> Result<std::ops::Range<usize>, Fault> {
        let end = addr.checked_add(len).ok_or(Fault)?;
        if end > self.len() {
            return Err(Fault);
        }
        Ok(addr as usize..end as usize)
    }
    pub(crate) fn get(&self, addr: u64, len: u64) -> Result<&[u8], Fault> {
        Ok(&self.0[self.range(addr, len)?])
    }
    pub(crate) fn get_mut(&mut self, addr: u64, len: u64) -> Result<&mut [u8], Fault> {
        let r = self.range(addr, len)?;
        Ok(&mut self.0[r])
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

#[cfg(test)]
mod tests {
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
}
