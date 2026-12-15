import Theorem16
import ScanMachine
import Readback.Unique

open HOM

def digits (xs : List Bool) : String :=
  String.ofList (xs.map (fun b => if b then '1' else '0'))

def casesToPrint : List PCP.Input :=
  [[], [⟨⟨false,[]⟩,⟨false,[]⟩⟩], [⟨⟨false,[]⟩,⟨true,[]⟩⟩],
   [⟨⟨false,[]⟩,⟨false,[false]⟩⟩], PCP.PaperExample.input,
   [⟨⟨true,[]⟩,⟨true,[]⟩⟩,⟨⟨true,[]⟩,⟨true,[]⟩⟩]]

def main : IO Unit := do
  let malformed : List (List Bool) := [[], [true], [false, false], [true,false,false],
    [true,true,false,false,false], [true,true,false,true,false,false,false]]
  for bs in malformed do
    if (PCPBitSyntax.read bs).isSome || PCPBitSyntax.translate bs != [] then
      throw (IO.userError "unexpected malformed PCP result")
  unless PCPBitSyntax.read [false] == some [] do throw (IO.userError "empty table")
  let body := Surface.Tree.lam .o (.var 1)
  unless Surface.Judgment.instantiate body (.var 0) == .lam .o (.var 1) do
    throw (IO.userError "capture")
  let eqv := Surface.LongNormal.convertible
  let u := GroundConversion.Ty.arr .o .o
  unless eqv [] u .c (.lam .o (.app .c (.var 0))) do
    throw (IO.userError "valid eta")
  -- In context z:o, lambda x. (lambda y. x) x reduces to the identity.
  -- Dropping x as if the inner function were independent would give lambda y. z.
  let depends := Surface.Tree.lam .o (.app body (.var 0))
  unless eqv [.o] u depends (.lam .o (.var 0)) && !(eqv [.o] u depends body) do
    throw (IO.userError "dependent eta")
  let paper := PCP.PaperExample.input
  let answer := Surface.erase PCP.PaperExample.solution
  unless (Manuscript.decode paper answer).map (List.map Fin.val) == some [0,1] do
    throw (IO.userError "decode")
  for bad in [Surface.Tree.var 0, .a, .app .a .a] do
    if (Manuscript.decode paper bad).isSome then throw (IO.userError "bad candidate")
  for p in casesToPrint do
    let sys := Manuscript.literalSystem p
    let bs := BinarySyntax.writeBits sys
    let packed := _root_.Matching.Scan.bits (_root_.Matching.Scan.instanceOf p)
    unless (MatchingSyntax.readSystem bs).isSome && (PCPBitSyntax.read (PCPBitSyntax.write p) == some p)
        && (_root_.Matching.Scan.read packed).isSome do throw (IO.userError "round trip")
    for corrupt in [bs.dropLast, bs ++ [true], bs ++ [false]] do
      if (BinarySyntax.readBits corrupt).isSome then throw (IO.userError "system framing")
    for corrupt in [packed.dropLast, packed ++ [true], packed ++ [false]] do
      if (_root_.Matching.Scan.read corrupt).isSome then throw (IO.userError "equation framing")
    let emptyRows : Surface.Problem := ⟨sys.unknown, []⟩
    let badOrder : Surface.Problem := ⟨.o, []⟩
    let wrongHead : Surface.Problem := ⟨sys.unknown, [(.a,.a)]⟩
    let outOfScope : Surface.Problem := ⟨sys.unknown, [(.var 1,.a)]⟩
    unless (MatchingSyntax.readSystem (BinarySyntax.writeBits emptyRows)).isSome do
      throw (IO.userError "empty rows")
    for bad in [badOrder, wrongHead, outOfScope] do
      if (MatchingSyntax.readSystem (BinarySyntax.writeBits bad)).isSome then
        throw (IO.userError "invalid system accepted")
    IO.println (digits bs)
    IO.println (digits packed)
