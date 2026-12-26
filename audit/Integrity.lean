import Lean
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := "Independent".toName}] {}
  let mut seen : Std.HashMap Name (Name × ConstantInfo) := {}
  let cwd ← IO.currentDir
  for m in env.header.moduleNames, d in env.header.moduleData do
    let path ← findOLean m
    if path.parent != some cwd then continue
    for c in d.constants do
      if c.isPartial then IO.println s!"partial {m} {c.name}"
      if let some (m',c') := seen[c.name]? then
        let sameType := c.type == c'.type
        let sameProof := c.value? true == c'.value? true
        IO.println s!"duplicate {c.name} {m'} {m} sameType={sameType} sameProof={sameProof} fullRecord={c == c'}"
        unless sameType do throw (.userError "duplicate with different type")
      seen := seen.insert c.name (m,c)
  IO.println s!"{seen.size} unique local names"
  for name in #["G.Poly.clip._unsafe_rec", "G.Poly.clip", "G.vec.eq_1"] do
    let some c := env.find? name.toName | throw (.userError name)
    IO.println s!"{name} partial={c.isPartial} unsafe={c.isUnsafe} type={c.type}"
    for (n,(_,cc)) in seen do
      if name.endsWith "_unsafe_rec" && cc.getUsedConstantsAsSet.contains c.name then
        IO.println s!"direct reference to {name} by {n}"
