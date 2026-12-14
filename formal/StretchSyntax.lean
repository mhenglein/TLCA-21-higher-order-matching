import StretchSpine

namespace Matching.StretchOps

open Callback (O D K H G Iter Vec Block feed raise closeBlock)
open Visibility
variable {Γ Δ : Ctx} {m i r : Nat}

def duplicate (y : Var Γ (G i r)) (x : Tm Γ (O i)) : Tm Γ (O i) :=
  feed (a := O i) (b := O i) (.var y) (fun _ => x)

def diagonal (y : Var Γ (G i r)) : Tm Γ (D i) :=
  .lam (duplicate (.vs y) (.var .vz))

def promote (w : Var Γ (K i)) (r : Nat) : Tm Γ (Multi i r) :=
  .lam (.app (.var (.vs w)) (diagonal .vz))

def unary (y : Var Γ (Signal i r m)) : Tm Γ (H i m) :=
  closeBlock (a := K i) m (feed (a := Multi i r) (b := O i)
    (.var (raise (K i) m y)) (fun j => promote (Callback.bound (K i) m j) r))

def supply (x : Vec r (Tm Γ (O i))) : Tm Γ (Multi i r) :=
  .lam (feed (a := O i) (b := O i) (.var .vz) (fun j => ren shift (x j)))

def projection (y : Var Γ (Signal i r m)) : Tm Γ (G i r) :=
  closeBlock (a := O i) r (feed (a := Multi i r) (b := O i)
    (.var (raise (O i) r y)) (fun _ => supply (fun j => .var (Callback.bound (O i) r j))))

theorem eval_duplicate (e : Assignment Tree Γ) (y : Var Γ (G i r)) (x : Tm Γ (O i)) :
    eval rigid e (duplicate y x) = runG (i := i) (e y) (fun _ => eval rigid e x) :=
  eval_feed _ _ _

theorem eval_promote (e : Assignment Tree Γ) (w : Var Γ (K i)) (r : Nat) :
    eval rigid e (promote w r) = (fun b => e w (fun z => runG (i := i) b (fun _ => z))) := by
  funext b
  apply congrArg (e w)
  funext z
  exact eval_duplicate (extend z (extend b e)) (.vs .vz) (.var .vz)

def collapsed (i r m : Nat) (y : Obj (Signal i r m)) : Obj (H i m) :=
  gather (a := K i) (b := O i) (m := m)
    (fun x => play (i := i) (r := r) (m := m) y
      (fun j b => x j (fun z => runG (i := i) b (fun _ => z))))

theorem eval_unary (e : Assignment Tree Γ) (y : Var Γ (Signal i r m)) :
    eval rigid e (unary y) = collapsed i r m (e y) := by
  apply vector_ext (a := K i) (b := O i) (m := m)
  intro x
  rw (config := { transparency := .default }) [unary,eval_close,eval_feed,eval_outer,collapsed,poured]
  apply congrArg (play (i := i) (r := r) (m := m) (e y))
  funext j
  rw (config := { transparency := .default }) [eval_promote]
  exact congrArg (fun f : Obj (K i) => fun b : Obj (G i r) =>
    f (fun z => runG (i := i) b (fun _ => z))) (eval_inner e x j)

theorem eval_supply (e : Assignment Tree Γ) (x : Vec r (Tm Γ (O i))) :
    eval rigid e (supply x) =
      (fun b => runG (i := i) b (fun j => eval rigid e (x j))) := by
  funext b
  rw (config := { transparency := .default }) [supply,eval]
  dsimp only
  rw [eval_feed]
  apply congrArg (runG (i := i) b)
  funext j;exact eval_lift _ _ _

theorem eval_projection (e : Assignment Tree Γ) (y : Var Γ (Signal i r m)) :
    eval rigid e (projection y) = mkG i (obsGate (i := i) (r := r) (m := m) (e y)) := by
  apply vector_ext (a := O i) (b := O i) (m := r)
  intro x
  rw (config := { transparency := .default }) [projection,eval_close,eval_feed,eval_outer,mkG,poured]
  apply congrArg (play (i := i) (r := r) (m := m) (e y))
  funext j
  rw (config := { transparency := .default }) [eval_supply]
  simp only [eval_inner]
  rfl

end Matching.StretchOps
