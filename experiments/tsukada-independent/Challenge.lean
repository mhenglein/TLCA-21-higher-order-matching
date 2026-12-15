import Theorem16
import Manuscript.RowValues

/- An audit probe. No new proof declarations or changes to the two reductions. -/
open HOM HOM.BinarySyntax HOM.Manuscript

def emitColumn (col : Column) : IO Unit := do
  let fields := [col.root, col.alloc, col.reader, col.target]
  let text := fields.map fun t =>
    String.ofList (((stream (termShape t)).flatMap BinaryCards.bits).map
      fun b => if b then '1' else '0')
  IO.println (String.intercalate " " text)

def profiles : IO Unit := do
  let flags := [false, true]
  let triples := fun (f : Bool → Bool → Bool → LocalAtom) =>
    flags.flatMap fun x => flags.flatMap fun y => flags.map fun z => f x y z
  let choices := flags.map LocalAtom.first ++ triples LocalAtom.next ++
    flags.map LocalAtom.ord ++ triples LocalAtom.gapEx ++ triples LocalAtom.gapEmpty
  for col in base do emitColumn col
  for spec in choices do
    match constraint spec with
    | none => IO.println "-"
    | some col => emitColumn col

def numeral (term : Surface.Tree) : Option Nat :=
  match Surface.infer [] term with
  | some ⟨.o, t⟩ => some (LazyGround.ground t)
  | _ => none

def challenge (filename : String) : IO Unit := do
  let lines := (← IO.FS.lines filename)
  if lines.isEmpty then throw (IO.userError "no examples")
  let mut checked := 0
  for line in lines do
    let name :: ix :: expected :: fields := line.splitOn " " | throw (IO.userError "line")
    let some ns := fields.mapM String.toNat? | throw (IO.userError "numbers")
    let some (raw, []) := parse ns.length ns | throw (IO.userError "tree")
    let some cand := readTerm raw | throw (IO.userError "term")
    unless stream (termShape cand) == ns do throw (IO.userError "stream")
    let p : PCP.Input ← match ix with
      | "equal" => pure [⟨⟨false,[]⟩,⟨false,[]⟩⟩]
      | "unequal" => pure [⟨⟨false,[]⟩,⟨true,[]⟩⟩]
      | "length" => pure [⟨⟨false,[]⟩,⟨false,[false]⟩⟩]
      | "empty" => pure []
      | _ => throw (IO.userError "table")
    let sys := literalSystem p
    let some typed := Surface.infer [] cand | throw (IO.userError "typing")
    unless typed.1 == sys.unknown do throw (IO.userError "type")
    let mut bad : List String := []
    for row in sys.equations, i in [1:sys.equations.length + 1] do
      checked := checked + 1
      if !(rowAnswer cand row) then bad := bad ++ [toString i]
      if (name == "ignore-state" && i == 27) || (name == "move-separator" && i == 32) then
        let left := Surface.Judgment.instantiate row.1 cand
        let ca := Surface.Tree.app .c .a
        unless row.2 == ca && numeral left == some (if i == 27 then 2 else 0) do
          throw (IO.userError "wrong numeral")
        if i == 27 then
          unless Surface.LongNormal.normal? [] .o left == some (.app .c ca) do
            throw (IO.userError "wrong normal form")
    let failures := if bad.isEmpty then "pass" else String.intercalate "," bad
    let solution := (decode p cand).map (List.map Fin.val)
    IO.println s!"{name} {ix} {failures} {repr solution}"
    unless failures == expected do throw (IO.userError "row disagreement")
    unless solution == (if bad.isEmpty then some [0] else none) do
      throw (IO.userError "decoder disagreement")
  IO.println s!"checked {checked} rows on {lines.size} cases"

def main (args : List String) : IO Unit := do
  match args with
  | [] => profiles
  | [file] => challenge file
  | _ => throw (IO.userError "usage: Challenge.lean [candidates]")
