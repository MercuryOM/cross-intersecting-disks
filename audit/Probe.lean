import Lean
import LeanExport.Parse
open Lean

def tagOf : ConstantInfo → String
  | .thmInfo _ => "thm"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "ind"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"
  | .quotInfo _ => "quot"
  | .defnInfo d => if d.safety == .safe then "def" else "bad-def"

def used (c : ConstantInfo) : NameSet := Id.run do
  let mut st := c.getUsedConstantsAsSet
  match c with
  | .recInfo r =>
    for a in r.rules do
      st := st.insert a.ctor ++ a.rhs.getUsedConstantsAsSet
  | .ctorInfo b => st := st.insert b.induct
  | .inductInfo a => st := st ++ NameSet.ofList a.all
  | _ => pure ()
  return st

def scanImport (mod output : String) : IO Environment := do
  let env ← importModules #[{module := mod.toName}] {}
  let tbl ← IO.FS.Handle.mk (output ++ ".tsv") .write
  let own ← IO.FS.Handle.mk (output ++ ".decls") .write
  let cwd ← IO.currentDir
  for m in env.header.moduleNames, d in env.header.moduleData do
    let path ← findOLean m
    let imps := d.imports.toList.map fun i => i.module.toString
    tbl.putStrLn s!"{m}\t{path}\t{String.intercalate " " imps}"
    if path.parent == some cwd then
      for c in d.constants do
        own.putStrLn s!"{m}\t{tagOf c}\t{c.isUnsafe}\t{c.name}"
  IO.println s!"{mod} imported modules={env.header.moduleNames.size}"
  return env

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let [mod,output,file] := args | throw (.userError "mod output file")
  let env ← scanImport mod output
  let ex ← IO.FS.withFile file .read fun h => LeanExport.parseStream (.ofHandle h)
  let g ← IO.FS.Handle.mk (output ++ ".graph") .write
  let mut ct := 0
  for (n,c) in ex.constMap do
    let some ref := env.find? n | throw (.userError s!"missing {n}")
    let some idx := env.getModuleIdxFor? n | throw (.userError s!"no origin {n}")
    let owner := env.header.moduleNames[idx]!
    if c.isUnsafe || ref.isUnsafe || tagOf c == "bad-def" then throw (.userError s!"unsafe {n}")
    if let .axiomInfo _ := c then
      unless #["propext","Classical.choice","Quot.sound"].contains n.toString do throw (.userError s!"axiom {n}")
    let ds := used c
    if tagOf ref != tagOf c || ds.toList != (used ref).toList then throw (.userError s!"mismatch {n}")
    for d in ds do
      unless ex.constMap.contains d do throw (.userError s!"missing edge {n} -> {d}")
    let deps := (ds.toList.map (·.toString)).toArray
    g.putStrLn (toJson (n.toString, tagOf c, owner.toString, deps)).compress
    ct := ct+1
  IO.println s!"matched name, kind, owner and direct dependencies for {ct} declarations"
