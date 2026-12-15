import QFCalls

/-! # Closed templates chosen by a finite set of bits

These terms abstract f and x first. No template abstracts the
unknown. The only other free data are the row flags.
-/

namespace Matching.Adversary.Five

variable {Γ : Ctx} {a : Ty} {m : Nat}

local infixl:70 " @@ " => ap

structure Flags where
  ordered : Bool
  src : Bool
  dst : Bool
  data : Bool

abbrev Kind := Basic ⊕ Flags

def singleFlag (r : Row m) (c : Hue m) : Kind :=
  match r with
  | .inl b => .inl b
  | .inr z =>
    let t := exam isData z
    .inr ⟨t.ordered,t.pick c,false,false⟩

def moveFlag (M : Queue.Machine m) (r : Row m) (a : Move m) : Kind :=
  match r with
  | .inl b => .inl b
  | .inr z =>
    let t := exam isData z
    .inr ⟨t.ordered,t.pick (.inl a.src),t.pick (.inl (dest M a)),t.pick (tape a)⟩

def errorP (f : Piece Γ Un) (x : Piece Γ Gnd) := f @@ (f @@ (f @@ x))

def setP (bad : Piece Γ Gnd) (i : Slot) (v : Piece Γ Un) : Bundle Γ :=
  fun j => if j = i then v else constP bad

def bothFieldsP (bad : Piece Γ Gnd) (j i : Slot) (u : Bundle Γ) : Bundle Γ :=
  fun l => if l = j then u j else setP bad i (u i) l

def testP (bad : Piece Γ Gnd) (s : Bool) (v : Piece Γ Bi) (x : Piece Γ Gnd) :=
  if s then v @@ bad @@ x else v @@ x @@ bad

def chosenP (sel : Bool) (v : Piece Γ Bi) (x : Piece Γ Gnd) :=
  if sel then v @@ x @@ x else x

def rootP (b : Kind) (f : Piece Γ Un) (x : Piece Γ Gnd) (k : Piece Γ OneChild) :=
  let bad := errorP f x
  let tag := darkP bad
  let call := fun (u : Bundle Γ) (t : Piece Γ Bi) => give k u @@ t
  match b with
  | .inl .spine => call (fun _ => constP bad) tag
  | .inl (.charge i) => call (setP bad i identP) tag
  | .inl (.count i) | .inl (.copy i) => call (setP bad i f) tag
  | .inl (.first i) => call (setP bad i (constP (f @@ x))) tag
  | .inl (.pair j i) => call (bothFieldsP bad j i (fun _ => identP)) tag
  | .inl (.path i s) => call (setP bad i identP) (projP s)
  | .inl .scope => call (setP bad .a identP) (projP false)
  | .inr t => getSpawn t.ordered t.src @@ k @@ identP @@ identP @@ f

def stopP (b : Kind) (f : Piece Γ Un) (x : Piece Γ Gnd) (u : Bundle Γ) (v : Piece Γ Bi) :=
  let bad := errorP f x
  match b with
  | .inl .spine => f @@ x
  | .inl (.charge i) => f @@ (u i @@ x)
  | .inl (.count i) | .inl (.copy i) => u i @@ x
  | .inl (.first i) => u i @@ bad
  | .inl (.pair j i) => u j @@ (u i @@ (f @@ x))
  | .inl (.path i s) => f @@ (u i @@ testP bad s v x)
  | .inl .scope => u .a @@ (v @@ (f @@ x) @@ bad)
  | .inr t => u .a @@ chosenP t.src v (u .d @@ (u .s @@ x))

def chainP (bad : Piece Γ Gnd) (s : Bool) (v : Piece Γ Bi) (w : Option (Piece Γ Bi))
    (x : Piece Γ Gnd) := testP bad s v (w.elim x (fun z => testP bad s z x))

def structuralP (b : Basic) (bad : Piece Γ Gnd) (u : Bundle Γ)
    (v : Piece Γ Bi) (w : Option (Piece Γ Bi))
    (call : Bundle Γ → Piece Γ Bi → Piece Γ Gnd) :=
  let tag := darkP bad
  let send := fun i z => call (setP bad i z) tag
  match b with
  | .spine => call (fun _ => constP bad) tag
  | .charge i | .count i => send i (u i)
  | .first i => send i (constP (u i @@ bad))
  | .copy i => send i (constP (send i (u i)))
  | .pair j i => send j (constP (call (bothFieldsP bad j i u) tag))
  | .path i s =>
    let z : Piece Γ Un := absP (wk (u i) @@
      chainP (wk bad) s (wk v) (w.map wk) (vr .vz))
    call (setP bad i z) (projP s)
  | .scope =>
    let y := call (setP bad .a identP) (projP false)
    send .a (constP (u .a @@ chainP bad false v w y))

def putP (b : Kind) (bad : Piece Γ Gnd) (u : Bundle Γ) (v : Piece Γ Bi)
    (k : Piece Γ TwoChild) :=
  let call := fun p t => give k p @@ t @@ t
  match b with
  | .inl z => structuralP z bad u v none call
  | .inr t =>
    let rest := putSpawn t.ordered t.dst t.data @@ k @@ u .g @@ u .d @@ u .s
    call (setP bad .a (constP (u .a @@ chosenP t.src v rest))) (darkP bad)

def getP (b : Kind) (bad : Piece Γ Gnd) (u : Bundle Γ) (v w : Piece Γ Bi)
    (k : Piece Γ OneChild) :=
  let call := fun p t => give k p @@ t
  match b with
  | .inl z => structuralP z bad u v (some w) call
  | .inr t =>
    let rest := getSpawn t.ordered t.dst @@ k @@ u .g @@ u .d @@ u .s
    call (setP bad .a (constP (u .a @@ chosenP t.src v (chosenP t.data w rest)))) (darkP bad)

abbrev Parameters := [Gnd,Un]
abbrev Template (a : Ty) := Piece [] (Un ⇒ Gnd ⇒ a)
abbrev RootTy := OneChild ⇒ Gnd

def rootCode (b : Kind) : Template RootTy :=
  absP (absP (absP (rootP b (vr (.vs (.vs .vz))) (vr (.vs .vz)) (vr .vz))))

def stopCode (b : Kind) : Template StopOp :=
  absP (absP (oneLam (stopP b (vr (acrossOne (.vs .vz))) (vr (acrossOne .vz))
    (varsAt (bundleOne Parameters)) (vr .vz))))

def putCode (b : Kind) : Template PutOp :=
  let f : Piece (TwoChild :: OneMore Parameters) Un := vr (.vs (acrossOne (.vs .vz)))
  let x : Piece (TwoChild :: OneMore Parameters) Gnd := vr (.vs (acrossOne .vz))
  let u := fun i => vr (Γ := TwoChild :: OneMore Parameters) (.vs (bundleOne Parameters i))
  absP (absP (fourLam (absP (absP (putP b (errorP f x) u (vr (.vs .vz)) (vr .vz))))))

def getCode (b : Kind) : Template GetOp :=
  let f : Piece (OneChild :: TwoMore Parameters) Un := vr (.vs (acrossTwo (.vs .vz)))
  let x : Piece (OneChild :: TwoMore Parameters) Gnd := vr (.vs (acrossTwo .vz))
  let u := fun i => vr (Γ := OneChild :: TwoMore Parameters) (.vs (bundleTwo Parameters i))
  absP (absP (fourLam (absP (absP (absP
    (getP b (errorP f x) u (vr (.vs (.vs .vz))) (vr (.vs .vz)) (vr .vz)))))))

def atCode (c : Template a) : Value a := valP blank c Nat.succ (0 : Nat)

end Matching.Adversary.Five
