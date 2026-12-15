import Lean

open Lean

-- Walk kernel values (including opaque bodies) without using the cached
-- axiom extension. Emit one adjacency list per reachable declaration.
def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .thmInfo _ => "thm"
  | .defnInfo _ => "def"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"
  | .inductInfo _ => "ind"
  | .quotInfo _ => "quot"

def main (roots : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Theorem16}, {module := `ScanMachine}] {}
  let kernel := env.toKernelEnv
  let mut todo := roots.toArray.map String.toName
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let name := todo.back!
    todo := todo.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some ci := kernel.find? name | throw (IO.userError s!"unresolved {name}")
    if ci.isUnsafe || ci.isPartial then throw (IO.userError s!"unsafe or partial {name}")
    let mod := (env.getModuleIdxFor? name).map (fun idx => env.header.moduleNames[idx.toNat]!)
    let deps := ci.getUsedConstantsAsSet.toList
    IO.println (Json.compress (toJson ([name.toString, (mod.getD .anonymous).toString,
      kind ci] ++ deps.map Name.toString)))
    todo := todo ++ deps.toArray
