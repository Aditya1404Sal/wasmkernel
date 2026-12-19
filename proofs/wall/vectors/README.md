# Wall vectors

The Lean model in `proofs/wall/` writes these files with `lake exe wall-vectors` (run from
`proofs/wall/`); they are committed, so the Rust tests in `crates/wasmkernel-lane/src/wall.rs` replay
them with no Lean installed. Do not edit them by hand: change the model, run `lake exe wall-vectors`,
and commit the files with the change. `lake exe wall-vectors --check` fails if a file is not what the
model writes.

## Every file

- Text with LF line ends, one case per line, fields separated by one space.
- Line 1 is the header: `# format <version> kind <kind> seed <seed>`. The format version changes when
  a line format changes; the seed is the SplitMix64 seed of the file's random cases.
- Other lines that start with `#` are comments; the readers skip them.
- A word is `0x` and 16 lowercase hex digits; a count is a decimal number.
- Random cases come from SplitMix64 (`Wall.SplitMix64.next` in `Wall/Basic.lean`), started at the
  header's seed; each output is one draw.
- `lake exe wall-vectors --dump <file> <case-id>` prints the full state of one case; each file says
  what its case ids are.

## `selftest.txt`

Checks the plumbing: the Rust reader and the Rust FNV-1a 64 against the Lean ones
(`Wall.fnv1a64`), which later files use to hash whole states. Test: `wall_selftest_fnv`.

```text
fnv <n> <w1> ... <wn> <hash>
```

- `hash` is FNV-1a 64 (offset basis `0xcbf29ce484222325`, prime `0x100000001b3`) over the 8 bytes of
  each word in little-endian order, first word first.
- The cases, in order: the empty list, `[0]`, `[2^64 - 1]`, then 16 random lists. A random list draws
  its length `1 + d % 64` from one draw `d`, then one draw per word. The seed is `0x77616c6c` ("wall").
- Case id: the line number (the header is line 1, so the cases are lines 2 to 20).
