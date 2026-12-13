-- Adaptation of LeanChecker.lean by Kim Morrison and Sebastian Ullrich.
-- Copyright (c) 2023 Kim Morrison. All rights reserved. Apache-2.0.
-- Modified by Jeremy Lawrence with OpenAI Codex, December 2026.
import Lean.Replay

/-!
Independent local verification driver adapted to the API of Lean 4.33.1.
The proof does not import this file. Read local object files only as data.
Start with ordinary pinned Mathlib imports, no research module imports.
Replay exactly the referenced local constants by dependency, including the
computations, using Lean's Environment.replay as in LeanChecker.lean.
-/
open Lean
abbrev Table := Std.HashMap Name ConstantInfo

def target : Name := `SixRoots.universal_six
def reference : Name := `SpecClosure.universal
def confirm : Name := `Checked.Six.Universal

def more (c : ConstantInfo) : NameSet := Id.run do
  let mut s := c.getUsedConstantsAsSet
  if let .inductInfo i := c then
    for n in i.all do s := s.insert n
  return s

def logLine (s : String) : IO Unit := do
  let f ← IO.getStdout
  f.putStrLn s
  f.flush

def lines (path : String) : IO (Array String) := do
  return ((← IO.FS.lines path).filter (· != ""))

def readOne (dir mod : String) : IO (Array ConstantInfo) := do
  let (d, _) ← readModuleData (System.FilePath.mk dir / (mod ++ ".olean"))
  if d.isModule then throw <| IO.userError s!"unexpected multipart module {mod}"
  return d.constants

def close (pool : Table) (base : Environment) : IO NameSet := do
  let mut todo := [target,reference]
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    if base.contains n then continue
    let some c := pool[n]? | throw <| IO.userError s!"missing {n}"
    if c.isUnsafe || c.isPartial then throw <| IO.userError s!"ineligible {n}"
    if let .axiomInfo _ := c then throw <| IO.userError s!"local axiom {n}"
    seen := seen.insert n
    for dep in more c do todo := dep :: todo
  return seen

def track (env : Environment) : IO Unit := do
  let mut todo := [confirm]
  let mut seen : NameSet := {}
  let mut ax : NameSet := {}
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.toKernelEnv.find? n | throw <| IO.userError s!"missing after replay {n}"
    if let .axiomInfo _ := c then
      ax := ax.insert n
      unless [`propext,`Classical.choice,`Quot.sound].contains n do
        throw <| IO.userError s!"unapproved axiom {n}"
    for dep in c.getUsedConstantsAsSet do todo := dep :: todo
  logLine s!"transitive names {seen.toList.length}"
  for n in ax do logLine s!"axiom {n}"

def confirmType (env : Environment) : IO Unit := do
  let some (.thmInfo _) := env.toKernelEnv.find? target | throw <| IO.userError "missing six-root theorem"
  let some (.defnInfo _) := env.toKernelEnv.find? reference | throw <| IO.userError "missing independent specification"
  if (env.toKernelEnv.find? confirm).isSome then throw <| IO.userError "confirmation name already occupied"
  let check : TheoremVal := {name := confirm, levelParams := [], type := mkConst reference, value := mkConst target}
  -- Negative control, the same term at an incompatible type must fail.
  let bad : TheoremVal := {check with type := mkConst `False}
  match env.toKernelEnv.addDeclCore 0 0 (.thmDecl bad) (cancelTk? := none) with
  | .ok _ => throw <| IO.userError "invalid type accepted"
  | .error (.declTypeMismatch ..) => logLine "incompatible declaration rejected"
  | .error _ => throw <| IO.userError "unexpected reason for rejection"
  let confirmed ← env.replay (({} : Table).insert confirm (.thmInfo check))
  track confirmed
  logLine s!"confirmed {target} against {reference}"

def main (args : List String) : IO Unit := do
  let [dir, mods, imports] := args | throw <| IO.userError "expected object directory, order and base import list"
  initSearchPath (← findSysroot)
  let names ← lines mods
  let ext ← lines imports
  let mut allowed : Array Import := #[]
  for x in ext do
    unless x == "Lean" || x.startsWith "Mathlib." do throw <| IO.userError s!"unexpected external input {x}"
    allowed := allowed.push {module := x.toName}
  let base ← importModules allowed {} (trustLevel := 0)
  if base.contains target || base.contains reference then throw <| IO.userError "unclean base"
  let mut pool : Table := {}
  let mut files : Std.HashMap Name String := {}
  for m in names do
    for c in (← readOne dir m) do
      if !pool.contains c.name then
        pool := pool.insert c.name c
        files := files.insert c.name m
  let selected ← close pool base
  logLine s!"local pool {pool.size}, selected {selected.toList.length}"
  let mut env := base
  let mut count := 0
  for m in names do
    let mut block : Table := {}
    for n in selected do
      if files[n]? == some m then
        if (env.toKernelEnv.find? n).isSome then throw <| IO.userError s!"duplicate {n}"
        block := block.insert n pool[n]!
    if block.isEmpty then continue
    logLine s!"begin {m} {block.size}"
    let time ← IO.monoMsNow
    env ← env.replay block
    for (n, _) in block do
      unless (env.toKernelEnv.find? n).isSome do throw <| IO.userError s!"not replayed {n}"
    count := count + block.size
    logLine s!"passed {m} {count} {(← IO.monoMsNow) - time}ms"
  unless count == selected.toList.length do throw <| IO.userError "incomplete traversal"
  confirmType env
