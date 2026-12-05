// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! A 9P2000.L test client: builds T messages and reads R messages.

use crate::p9::{HDR, Qid};

/// Builds a T message body; `frame` adds the header.
pub(crate) struct Enc(Vec<u8>);

impl Enc {
    pub(crate) fn new() -> Enc {
        Enc(Vec::new())
    }

    pub(crate) fn u8(mut self, v: u8) -> Enc {
        self.0.push(v);
        self
    }

    pub(crate) fn u16(mut self, v: u16) -> Enc {
        self.0.extend_from_slice(&v.to_le_bytes());
        self
    }

    pub(crate) fn u32(mut self, v: u32) -> Enc {
        self.0.extend_from_slice(&v.to_le_bytes());
        self
    }

    pub(crate) fn u64(mut self, v: u64) -> Enc {
        self.0.extend_from_slice(&v.to_le_bytes());
        self
    }

    pub(crate) fn str(self, s: &str) -> Enc {
        self.u16(s.len() as u16).bytes(s.as_bytes())
    }

    pub(crate) fn bytes(mut self, b: &[u8]) -> Enc {
        self.0.extend_from_slice(b);
        self
    }

    pub(crate) fn frame(self, kind: u8, tag: u16) -> Vec<u8> {
        let mut out = ((HDR + self.0.len()) as u32).to_le_bytes().to_vec();
        out.push(kind);
        out.extend_from_slice(&tag.to_le_bytes());
        out.extend_from_slice(&self.0);
        out
    }
}

/// Reads an R frame: its header, then fields in order.
pub(crate) struct Dec<'a> {
    frame: &'a [u8],
    at: usize,
}

impl<'a> Dec<'a> {
    pub(crate) fn new(frame: &'a [u8]) -> Dec<'a> {
        assert!(frame.len() >= HDR, "a frame under 7 bytes");
        assert_eq!(
            u32::from_le_bytes(frame[..4].try_into().unwrap()) as usize,
            frame.len(),
            "size field"
        );
        Dec { frame, at: HDR }
    }

    pub(crate) fn kind(&self) -> u8 {
        self.frame[4]
    }

    pub(crate) fn tag(&self) -> u16 {
        u16::from_le_bytes([self.frame[5], self.frame[6]])
    }

    pub(crate) fn take(&mut self, n: usize) -> &'a [u8] {
        let out = &self.frame[self.at..self.at + n];
        self.at += n;
        out
    }

    pub(crate) fn u8(&mut self) -> u8 {
        self.take(1)[0]
    }

    pub(crate) fn u16(&mut self) -> u16 {
        u16::from_le_bytes(self.take(2).try_into().unwrap())
    }

    pub(crate) fn u32(&mut self) -> u32 {
        u32::from_le_bytes(self.take(4).try_into().unwrap())
    }

    pub(crate) fn u64(&mut self) -> u64 {
        u64::from_le_bytes(self.take(8).try_into().unwrap())
    }

    pub(crate) fn str(&mut self) -> String {
        let n = usize::from(self.u16());
        String::from_utf8(self.take(n).to_vec()).unwrap()
    }

    pub(crate) fn qid(&mut self) -> Qid {
        Qid {
            kind: self.u8(),
            version: self.u32(),
            path: self.u64(),
        }
    }

    pub(crate) fn rest(&self) -> usize {
        self.frame.len() - self.at
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::p9::{R_VERSION, T_VERSION, Writer};

    #[test]
    fn enc_and_dec_round_trip_a_frame() {
        let q = Qid {
            kind: 0x80,
            version: 7,
            path: 9,
        };
        let mut w = Writer::new();
        w.u32(8192).str("9P2000.L").qid(&q);
        let f = w.finish(R_VERSION, 5);
        let mut d = Dec::new(&f);
        assert_eq!(
            (d.kind(), d.tag(), d.u32(), d.str(), d.qid(), d.rest()),
            (R_VERSION, 5, 8192, "9P2000.L".into(), q, 0)
        );
        let t = Enc::new()
            .u32(8192)
            .str("9P2000.L")
            .frame(T_VERSION, 0xffff);
        assert_eq!(&t[..7], &[21, 0, 0, 0, T_VERSION, 0xff, 0xff]);
    }
}
