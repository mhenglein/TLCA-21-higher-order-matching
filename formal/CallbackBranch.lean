import CallbackProgram

namespace Matching.Callback

variable {Γ : Ctx} {m i : Nat} {c : Bool}

theorem bind_choice (e : Env Γ) (p j : Fin m) (x : Tm Γ (O i)) (z : Cell) :
    value c (extendBy (a := O i) z e) (if p = j then .var .vz else ren shift x) =
      (if p = j then z else (value c e x : Cell)) := by
  by_cases h : p = j
  · rw [ite_eq_left h]; exact (ite_eq_left h).symm
  · rw [ite_eq_right h]
    exact (value_shift _ _ _).trans (ite_eq_right h).symm

theorem run_drive (n : Nat) (e : Env Γ) (g : Panel Γ i m) (v : Ports Γ i m)
    (j : Fin m) (s : Word m) (x : Tm Γ (O i)) :
    value c e (drive n g v j s x) =
      sweep (loadG e g) (loadR e v) j n s (value c e x) := by
  induction n generalizing Γ s with
  | zero =>
    rw [drive,feed_app]
    exact congrArg (loadG e g s) (funext (run_point e v j x))
  | succ n ih =>
    rw [drive,feed_app]
    apply congrArg (loadG e g s)
    funext p
    by_cases h : p ∈ s
    · rw [ite_eq_left h]
      exact (run_point _ _ _ _ _).trans (ite_eq_left h).symm
    · rw [ite_eq_right h]
      refine Eq.trans ?_ (ite_eq_right h).symm
      rw [value_app,fun_body]
      apply congrArg (fun f => ask (loadR e v p) (make f))
      funext z
      exact (ih _ _ _ _ _).trans
        (congrArg (sweep (loadG e g) (loadR e v) j n (p :: s)) (bind_choice e _ _ x z))

theorem run_program (e : Env Γ) (g : Panel Γ i m) (j : Fin m) (r : Row m) :
    host (value c e (program g j)) r = short (loadG e g) r j := by
  refine (opened (c := c) (a := K i) (b := O i) e r _).trans ?_
  rw [run_drive]
  have y : loadG (pushAll (a := K i) e r) (fun s => raise (K i) m (g s)) = loadG e g := by
    funext s
    exact congrArg (gate (i := i) (m := m))
      (raised (a := K i) e r (g s))
  have w : loadR (pushAll (a := K i) e r) (bound (K i) m) = r :=
    funext (at_bound (a := K i) e r)
  have u : value c (pushAll (a := K i) e r) (straight (bound (K i) m j)) = line (r j) :=
    congrArg line (at_bound (a := K i) e r j)
  rw [y,w,u]; rfl

end Matching.Callback
