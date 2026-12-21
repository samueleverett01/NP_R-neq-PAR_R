/-
Phase 5 helper: print the elaborated type of constants from given modules.
Input file: one line per query, `modules<TAB>constant`, where `modules` is a
comma-separated import list. Queries with the same import list share one
environment. Output: `modules<TAB>constant<TAB>type`.
-/
import Lean
open Lean

unsafe def main (args : List String) : IO UInt32 := do
  let listFile : System.FilePath := ⟨args.head!⟩
  initSearchPath (← findSysroot)
  let lines := (← IO.FS.lines listFile).filter (· ≠ "")
  let mut groups : Array (String × Array String) := #[]
  for l in lines do
    let parts := l.splitOn "\t"
    let ms := parts[0]!
    let c := parts[1]!
    match groups.findIdx? (·.1 == ms) with
    | some i => groups := groups.modify i fun (m, cs) => (m, cs.push c)
    | none => groups := groups.push (ms, #[c])
  for (ms, cs) in groups do
    let imports := (ms.splitOn ",").toArray.map fun m => ({ module := m.toName } : Import)
    let out ← withImportModules imports {} fun env => do
      let mut byStr : Std.HashMap String ConstantInfo := {}
      let need := cs.filter fun c => (env.find? c.toName).isNone
      if !need.isEmpty then
        byStr := env.constants.fold (init := byStr) fun acc n ci =>
          let s := toString n
          if need.contains s then acc.insert s ci else acc
      let mut res : Array String := #[]
      for c in cs do
        let ci? := (env.find? c.toName).orElse fun _ => byStr[c]?
        match ci? with
        | some ci => res := res.push s!"{ms}\t{c}\t{ci.levelParams}\t{ci.type}"
        | none => res := res.push s!"{ms}\t{c}\tMISSING"
      pure res
    for r in out do IO.println r
  return 0
