import StretchGate

namespace Matching.StretchOps

open Callback (O D K H G Iter Vec Block feed raise closeBlock)
open Visibility
open CompleteHead (altered)

variable {Γ : Ctx} {i r m n : Nat}

def rebuilt (i r m : Nat) (y : Obj (Signal i r m)) : Obj (Signal i r m) :=
  gather (a := Multi i r) (b := O i) (m := m)
    (fun x => play (i := i) (r := r) (m := m) y
      (fun j => expandCall (i := i) (obsGate (i := i) (r := r) (m := m) y) (x j)))

/-- Uniform safety for a supplied term, even under varying
higher-order arguments that evaluate their inputs repeatedly. -/
theorem rebuild_safe (t : Tm Γ (Signal i r m)) (n : Nat) :
    Safe (Signal i r m) (altered (fun _ => eval rigid reflectVars t) n
      (rebuilt i r m (eval rigid reflectVars t))) := by
  let y := eval rigid reflectVars t
  let P := obsGate (i := i) (r := r) (m := m) y
  have main := compare_term (P := P) (n := n) t (fun _ => reflectVars)
    (fun _ => reflectVars) reflectVars (fun j => compare_bare (bare_var _ j.level) _ _)
  apply safe_vector (a := Multi i r) (b := O i)
  intro x p
  rw (config := { transparency := .default }) [altered_pour,rebuilt,poured]
  have q := compare_vector (a := Multi i r) (b := O i) main x
    (fun z _ b => runG (i := i) b z)
    (fun j => expandCall (i := i) P (x (some n) j))
    (fun j => compare_call _ (p j))
  exact q.2 rfl

end Matching.StretchOps
