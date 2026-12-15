import QFControls

/-! Smoke tests on concrete substitutions using both recovery and normal forms. -/

open Matching Matching.Adversary Matching.Adversary.Five

def twoMove (take : Bool) : Program (forced take) Unit :=
  .move ⟨⟨0,false,false⟩,false,true⟩ () ()
    (.move ⟨⟨1,true,false⟩,true,take⟩ (.inl false) (.inl true)
      (.stop ⟨⟨2,true,true⟩,rfl⟩ (.inl false)))

def pairX (take : Bool) := (realizeScript (twoMove take) (ports_complete _)).term

def islandX := (realizeScript (M := islands false) (.stop ⟨⟨1,false,false⟩,rfl⟩ ())
  (ports_complete _)).term

/-- The put's child uses only older fields and an older tag. A literal
walk through the syntax would leave a bit pending and report a false run. -/
def skipMove (steal : Bool) : MakeRoot (singleState true) := fun {_ Γ} full ops =>
  let s := shelfShift ops acrossOne
  let a : Move 1 := ⟨⟨0,false,false⟩,false,true⟩
  let e : End (singleState true) := ⟨⟨0,false,false⟩,rfl⟩
  oneLam (putTerm s a (full _ rfl) (bundleOne Γ) .vz
    (stopTerm (shelfShift s acrossTwo) e (full _ trivial)
      (fun i => acrossTwo (bundleOne Γ i)) (if steal then .vs .vz else acrossTwo .vz)))

def skipX (steal : Bool) := (realizeRoot (skipMove steal) (ports_complete _)).term

/-- A move is nested inside a field. Its child returns the older field
applied to the captured endpoint. Replace that field by a fresh g to
give a negative control. -/
def captured (fresh : Bool) : MakeRoot (singleState true) := fun {_ Γ} full ops =>
  let s := shelfShift ops acrossOne
  let f := bundleOne Γ
  let a : Move 1 := ⟨⟨0,false,false⟩,false,true⟩
  let e : End (singleState true) := ⟨⟨0,false,false⟩,rfl⟩
  let ref : Var (TwoMore (Gnd :: OneMore Γ)) Un :=
    if fresh then bundleTwo _ .g else acrossTwo (.vs (f .a))
  let inner : Piece (TwoMore (Gnd :: OneMore Γ)) Gnd :=
    ap (vr ref) (vr (acrossTwo .vz))
  let field : Piece (OneMore Γ) Un :=
    absP (putTerm (shelfShift s shift) a (full _ rfl) (fun i => .vs (f i)) (.vs .vz) inner)
  let args : Bundle (OneMore Γ) := fun i => if i = .a then field else vr (f i)
  oneLam (ap (give (a := Bi ⇒ Gnd) (label s (.stop e) (full _ trivial)) args) (vr .vz))

def captureX (fresh : Bool) := (realizeRoot (captured fresh) (ports_complete _)).term

def productCheck {m : Nat} {Γ : Ctx} (M : Queue.Machine m) (x : Tm Γ (GoalTy M)) : Bool :=
  testConv (sub (Matching.push x empty) (equation M).lhs) (sub empty (equation M).rhs)

def test {m : Nat} (label : String) (M : Queue.Machine m)
    (x : Tm [] (GoalTy M)) (expected : Source.Log) : IO Unit := do
  let got := recover M x
  unless got == expected && M.final (Source.drive M M.start got) &&
      Source.replay got [] == some [] do
    throw (IO.userError s!"{label} unexpected log {repr got}")
  unless productCheck M x && testRows M (Matching.push x empty) do
    throw (IO.userError s!"{label} closed check failed")
  IO.println s!"{label} closed {repr got} PASS"
  let foreign := (GoalTy M ⇒ Ty.atom 7)
  let y : Tm [foreign] (GoalTy M) :=
    .app (.lam (sub empty x)) (.var .vz)
  unless recoverOpen M y == expected && productCheck M y do
    throw (IO.userError s!"{label} open check failed")
  IO.println s!"{label} open, peak {peak y} PASS"

def reject {m : Nat} (label : String) (M : Queue.Machine m) (x : Tm [] (GoalTy M)) :
    IO Unit := do
  if testRows M (Matching.push x empty) then throw (IO.userError s!"{label} wrongly accepted")
  IO.println s!"{label} rejected PASS"

def buildTest {m : Nat} (label : String) (M : Queue.Machine m) (l : Source.Log)
    (expect : Bool) : IO Unit := do
  match compileLog M l with
  | some x =>
    unless expect && recover M x.term == l && peak x.term == 5 &&
        (symbols x.term).isEmpty && testRows M (Matching.push x.term empty) do
      throw (IO.userError s!"{label} unsuccessful round trip")
    IO.println s!"{label} log to solution to log PASS"
  | none =>
    if expect then throw (IO.userError s!"{label} unexpectedly rejected")
    IO.println s!"{label} invalid log PASS"

def main : IO Unit := do
  buildTest "nonfinal" (singleState false) [] false
  buildTest "empty get" (singleState true) [.get false] false
  buildTest "unconsumed put" (singleState true) [.put true] false
  buildTest "reversed" (singleState true) [.put false,.put true,.get true,.get false] false
  buildTest "immediate" (islands true) [] true
  buildTest "two actions" (forced true) [.put true,.get true] true
  buildTest "four actions" (singleState true) [.put false,.put true,.get false,.get true] true
  reject "empty, rigid replacement" (singleState false) (.con 42)
  reject "empty, rigid result" (singleState false) (spare [] _)
  reject "unreachable" (islands false) islandX
  reject "wrong bit" (forced false) (pairX false)
  reject "stolen tag" (singleState true) (skipX true)
  reject "captured, fresh g" (singleState true) (captureX true)
  test "captured, older a" (singleState true) (captureX false) []
  test "skipped put" (singleState true) (skipX false) []
  test "forced pair" (forced true) (pairX true) [.put true, .get true]
