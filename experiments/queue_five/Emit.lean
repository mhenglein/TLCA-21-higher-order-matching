import QFControls

/-! The six control instances from QFControls, printed using the public code. -/

open Matching Matching.Adversary Matching.Adversary.Five

def exampleProblem : String → Option Problem
  | "empty" => some (equation (singleState false))
  | "immediate" => some (equation (singleState true))
  | "unreachable" => some (equation (islands false))
  | "nonzero" => some (equation (islands true))
  | "wrong" => some (equation (forced false))
  | "pair" => some (equation (forced true))
  | _ => none

def main (args : List String) : IO Unit := do
  let [arg] := args | throw (IO.userError "Supply one example name")
  let some problem := exampleProblem arg | throw (IO.userError "Unknown example")
  let line := (Run.output problem).foldl
    (fun (s : String) b => s.push (if b then '1' else '0')) ""
  IO.print line
