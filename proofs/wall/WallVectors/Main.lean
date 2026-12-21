-- SPDX-License-Identifier: MIT
-- Copyright (C) 2026 unkernel contributors

import WallVectors.Selftest
import WallVectors.Leaf
import WallVectors.Walk
import WallVectors.Fence
import WallVectors.TlbOps
import WallVectors.Traces
import WallVectors.Ring

/-!
`wall-vectors`: writes the vector files the Rust tests replay. Run it from `proofs/wall/`.

- `wall-vectors` writes every file into `vectors/`.
- `wall-vectors --check` regenerates them in memory and exits 1, naming the first differing file and
  line, if a committed file is not what the model writes.
- `wall-vectors --dump <file> <case-id>` prints the full state of one case.
-/

open Wall.Vectors

/-- Every vector file, in the order they are written and checked. -/
def files : List VectorFile := [selftest, leaf, walk, fence, tlbops, traces, ring]

def dir : System.FilePath := "vectors"

/-- A file's text: its lines, each ended by LF. -/
def content (f : VectorFile) : String :=
  String.join ((f.lines ()).toList.map (· ++ "\n"))

def usage : String :=
  "usage: wall-vectors [--check | --dump <file> <case-id>]  (run from proofs/wall)"

def writeAll : IO UInt32 := do
  for f in files do
    IO.FS.writeFile (dir / f.name) (content f)
    IO.println s!"wall-vectors: wrote {dir / f.name}"
  return 0

/-- Where two lines first differ: the 1-based field and both fields. -/
def fieldDiff (want found : String) : String :=
  let ws := want.splitOn " "
  let fs := found.splitOn " "
  let n := (List.range (max ws.length fs.length)).find? (fun i => ws[i]? != fs[i]?) |>.getD 0
  s!"field {n + 1}: model {ws[n]?.getD "(none)"}, file {fs[n]?.getD "(none)"}"

/-- The first line that differs between the model's text and the file's, as a message. -/
def firstDiff (path : System.FilePath) (want found : String) : String :=
  let ws := want.splitOn "\n"
  let fs := found.splitOn "\n"
  let i := (List.range (max ws.length fs.length)).find? (fun i => ws[i]? != fs[i]?) |>.getD 0
  match ws[i]?, fs[i]? with
  | some w, some f => s!"{path}:{i + 1}: {fieldDiff w f}"
  | some _, none => s!"{path}:{i + 1}: the file ends early"
  | none, _ => s!"{path}:{i + 1}: the file has more lines than the model"

def checkAll : IO UInt32 := do
  for f in files do
    let path := dir / f.name
    unless (← path.pathExists) do
      IO.eprintln s!"wall-vectors: {path} is missing; run `lake exe wall-vectors`"
      return 1
    let found ← IO.FS.readFile path
    let want := content f
    if found != want then
      IO.eprintln s!"wall-vectors: {firstDiff path want found}"
      return 1
  IO.println s!"wall-vectors: {files.length} file(s) match the model"
  return 0

def dumpCase (name id : String) : IO UInt32 := do
  match files.find? (·.name == name) with
  | none =>
    IO.eprintln s!"wall-vectors: no vector file {name}; files: {files.map (·.name)}"
    return 2
  | some f =>
    match f.dump id with
    | .ok text =>
      IO.println text
      return 0
    | .error msg =>
      IO.eprintln s!"wall-vectors: {msg}"
      return 2

def main (args : List String) : IO UInt32 := do
  unless (← dir.isDir) do
    IO.eprintln s!"wall-vectors: no {dir}/ here; {usage}"
    return 2
  match args with
  | [] => writeAll
  | ["--check"] => checkAll
  | ["--dump", name, id] => dumpCase name id
  | _ =>
    IO.eprintln usage
    return 2
