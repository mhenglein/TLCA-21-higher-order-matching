import QFRows

/-! # Fixed closed terms for the nested binder in the word score

The callback is a term of order three. It takes the unary marker
and the three fields. A selected binding calls it four times.
-/

namespace Matching.Adversary.Five

variable {Γ : Ctx} {a : Ty}

local infixl:70 " @@ " => ap

def identP : Piece Γ Un := absP (vr .vz)
def constP (t : Piece Γ Gnd) : Piece Γ Un := absP (wk t)
def darkP (t : Piece Γ Gnd) : Piece Γ Bi := absP (wk (constP t))
def markP (p : Piece Γ Un) : Piece Γ Bi :=
  absP (absP (wk (wk p) @@ vr (.vs .vz)))
def projP (s : Bool) : Piece Γ Bi :=
  if s then absP (absP (vr .vz)) else absP (absP (vr (.vs .vz)))

abbrev Work := Un ⇒ Un ⇒ Un ⇒ Gnd
abbrev Hook := Un ⇒ Work

def beforeP (b : Piece Γ Hook) (s : Piece Γ Un) : Piece Γ Un :=
  absP (wk b @@ wk s @@ constP (vr .vz) @@ constP (vr .vz) @@ identP)

def bothP (b : Piece Γ Hook) (s : Piece Γ Un) : Piece Γ Un :=
  absP (wk b @@ wk (beforeP b s) @@ identP @@ constP (vr .vz) @@ identP)

def bindP (ordered selected : Bool) : Piece Γ (Hook ⇒ Work) :=
  let b : Piece (Un :: Un :: Un :: Hook :: Γ) Hook := vr (.vs (.vs (.vs .vz)))
  let g : Piece (Un :: Un :: Un :: Hook :: Γ) Un := vr (.vs (.vs .vz))
  let d : Piece (Un :: Un :: Un :: Hook :: Γ) Un := vr (.vs .vz)
  let s : Piece (Un :: Un :: Un :: Hook :: Γ) Un := vr .vz
  let rest := b @@ identP @@ identP @@ identP @@ bothP b s
  absP (absP (absP (absP
    (if selected then
      b @@ (if ordered then g else identP) @@ identP @@ constP (d @@ rest) @@ identP
    else b @@ identP @@ g @@ d @@ s))))

def binding (ordered selected : Bool) (b : U Nat → Computation Nat) : Computation Nat :=
  fun g d s => if selected then
    b (if ordered then g else id) id (constU (d (b id id id (both b s)))) id
  else b id g d s

theorem val_bindP (ordered selected : Bool) (e : Assignment Nats Γ) :
    valP e (bindP ordered selected) = binding ordered selected := by
  cases selected <;> cases ordered <;> rfl

theorem binding_eq {C : Type} (t : Test C) (c : C) :
    binding t.ordered (t.pick c) = bindMark t c := rfl

def workFrame (Γ : Ctx) : Bundle (Un :: Un :: Un :: Γ) :=
  tuple identP (vr (.vs (.vs .vz))) (vr (.vs .vz)) (vr .vz)

def getHook (Γ : Ctx) : Piece (OneChild :: Γ) Hook :=
  let k : Piece (Un :: Un :: Un :: Un :: OneChild :: Γ) OneChild :=
    vr (.vs (.vs (.vs (.vs .vz))))
  let p : Piece (Un :: Un :: Un :: Un :: OneChild :: Γ) Un := vr (.vs (.vs (.vs .vz)))
  fourLam (give k (workFrame _) @@ markP p)

def putHook (Γ : Ctx) : Piece (Un :: TwoChild :: Γ) Hook :=
  let k : Piece (Un :: Un :: Un :: Un :: Un :: TwoChild :: Γ) TwoChild :=
    vr (.vs (.vs (.vs (.vs (.vs .vz)))))
  let p : Piece (Un :: Un :: Un :: Un :: Un :: TwoChild :: Γ) Un := vr (.vs (.vs (.vs (.vs .vz))))
  let q : Piece (Un :: Un :: Un :: Un :: Un :: TwoChild :: Γ) Un := vr (.vs (.vs (.vs .vz)))
  fourLam (give k (workFrame _) @@ markP p @@ markP q)

def getSpawn (ordered dst : Bool) : Piece Γ (OneChild ⇒ Work) :=
  absP (bindP ordered dst @@ getHook Γ)

def putSpawn (ordered dst data : Bool) : Piece Γ (TwoChild ⇒ Work) :=
  absP (bindP ordered dst @@ absP (bindP ordered data @@ putHook Γ))

theorem val_getSpawn (ordered dst : Bool) (e : Assignment Nats Γ) :
    valP e (getSpawn ordered dst) = fun k : Value OneChild => binding ordered dst
      (fun p g d s => invoke k (frame g d s) (mark p)) := by
  funext k
  exact congrFun (val_bindP ordered dst (bindVal (a := OneChild) k e))
    (fun p g d s => invoke k (frame g d s) (mark p))

theorem val_putSpawn (ordered dst data : Bool) (e : Assignment Nats Γ) :
    valP e (putSpawn ordered dst data) = fun k : Value TwoChild => binding ordered dst
      (fun p => binding ordered data (fun q g d s => invoke k (frame g d s) (mark p) (mark q))) := by
  funext k
  let env := fun {a} (x : Var (TwoChild :: Γ) a) => bindVal (a := TwoChild) k e x
  refine Eq.trans (congrFun (val_bindP ordered dst env)
    (valP env (absP (bindP ordered data @@ putHook Γ)))) ?_
  apply congrArg (binding ordered dst)
  funext p
  exact congrFun (val_bindP ordered data (bindVal (a := Un) p env))
    (fun q g d s => invoke k (frame g d s) (mark p) (mark q))

end Matching.Adversary.Five
