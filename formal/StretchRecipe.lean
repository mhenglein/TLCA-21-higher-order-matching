import StretchBack

namespace Matching.StretchOps

open Callback (O D K H G Iter Vec Block feed raise closeBlock)
open Visibility
variable {Γ : Ctx} {i r m : Nat}

theorem recipe (e : Assignment Tree Γ) (p : Var Γ (G i r)) (h : Var Γ (H i m))
    (y : Obj (Signal i r m))
    (a : e p = mkG i (obsGate (i := i) (r := r) (m := m) y))
    (b : e h = collapsed i r m y) :
    eval rigid e (back p h) = rebuilt i r m y := by
  apply vector_ext (a := Multi i r) (b := O i) (m := m)
  intro v
  rw (config := { transparency := .default }) [back,eval_close,eval_feed,eval_outer,b,collapsed,poured,rebuilt,poured]
  apply congrArg (play (i := i) (r := r) (m := m) y)
  funext j w
  dsimp only
  rw (config := { transparency := .default }) [eval_package]
  have out := eval_outer e v p
  have inn := eval_inner e v j
  rw (config := { transparency := .default }) [eval] at out inn
  rw (config := { transparency := .default }) [out,a,inn]
  apply congrArg (v j)
  unfold stretch
  apply congrArg (mkG i)
  funext z
  rw (config := { transparency := .default }) [run_mk]

end Matching.StretchOps
