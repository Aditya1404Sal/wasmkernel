// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! kwcmd's side of one host-command run, over any byte stream (tests only).

use crate::tty::{Frame, FrameParser, encode_frame};
use std::io::{Read, Write};

const START: u8 = 1;
const DATA: u8 = 2;
const EXIT: u8 = 4;
const ERROR: u8 = 5;
const EOF: u8 = 7;
const STDERR: u8 = 8;
const STDIN: u8 = 9;
const ARG: u8 = 10;
const ENV: u8 = 11;

/// The fields of kwcmd's START frame.
pub(crate) struct CmdStart {
    pub version: u16,
    pub ttys: u16,
    pub rows: u16,
    pub cols: u16,
    pub pid: u32,
    pub uid: u32,
    pub gid: u32,
    pub cwd: String,
}

impl CmdStart {
    /// The START payload: the 20 fixed bytes, then the working directory.
    pub(crate) fn payload(&self) -> Vec<u8> {
        let mut p = Vec::new();
        for v in [self.version, self.ttys, self.rows, self.cols] {
            p.extend_from_slice(&v.to_le_bytes());
        }
        for v in [self.pid, self.uid, self.gid] {
            p.extend_from_slice(&v.to_le_bytes());
        }
        p.extend_from_slice(self.cwd.as_bytes());
        p
    }
}

impl Default for CmdStart {
    fn default() -> CmdStart {
        CmdStart {
            version: 1,
            ttys: 0,
            rows: 24,
            cols: 80,
            pid: 100,
            uid: 0,
            gid: 0,
            cwd: "/".to_string(),
        }
    }
}

/// kwcmd's side of one run.
pub(crate) struct FakeKwcmd<S: Read + Write> {
    s: S,
    parser: FrameParser,
    eof: bool,
}

/// What one run produced, as kwcmd saw it.
#[derive(Default)]
pub(crate) struct CmdResult {
    pub stdout: Vec<u8>,
    pub stderr: Vec<u8>,
    pub exit: Option<Vec<u8>>,
    pub error: Option<String>,
    pub stdin_asks: usize,
    pub max_frame: usize,
}

impl<S: Read + Write> FakeKwcmd<S> {
    /// Sends ARG for each of `argv`, ENV for each of `env`, then START.
    pub(crate) fn start(s: S, argv: &[&str], env: &[&str], st: &CmdStart) -> FakeKwcmd<S> {
        let mut k = FakeKwcmd {
            s,
            parser: FrameParser::default(),
            eof: false,
        };
        for a in argv {
            k.send(ARG, a.as_bytes());
        }
        for e in env {
            k.send(ENV, e.as_bytes());
        }
        k.send(START, &st.payload());
        k
    }

    fn send(&mut self, kind: u8, payload: &[u8]) {
        let _ = self.s.write_all(&encode_frame(kind, 0, payload));
    }

    /// The host's next frame; None at end of file.
    pub(crate) fn next(&mut self) -> Option<Frame> {
        loop {
            if let Some(f) = self.parser.next() {
                return Some(f);
            }
            if self.eof {
                return None;
            }
            let mut b = [0u8; 16_384];
            match self.s.read(&mut b) {
                Ok(0) | Err(_) => self.eof = true,
                Ok(n) => self.parser.push(&b[..n]),
            }
        }
    }

    /// DATA, or EOF for None.
    pub(crate) fn stdin(&mut self, data: Option<&[u8]>) {
        match data {
            Some(d) => {
                for c in d.chunks(60_000) {
                    self.send(DATA, c);
                }
            }
            None => self.send(EOF, &[]),
        }
    }

    /// Answers each STDIN in turn (EOF after the list) and collects the rest to end of file.
    pub(crate) fn run(mut self, stdin: &[&[u8]]) -> CmdResult {
        let mut r = CmdResult::default();
        let mut it = stdin.iter();
        while let Some(f) = self.next() {
            r.max_frame = r.max_frame.max(f.payload.len());
            match f.kind {
                STDIN => {
                    r.stdin_asks += 1;
                    self.stdin(it.next().copied());
                }
                DATA => r.stdout.extend_from_slice(&f.payload),
                STDERR => r.stderr.extend_from_slice(&f.payload),
                EXIT => r.exit = Some(f.payload),
                ERROR => r.error = Some(String::from_utf8_lossy(&f.payload).into_owned()),
                _ => {}
            }
        }
        r
    }
}
