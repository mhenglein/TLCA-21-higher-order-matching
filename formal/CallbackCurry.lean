import CallbackBind

namespace Matching.Callback

variable {Γ Δ : Ctx} {a b : Ty} {m i : Nat} {c : Bool}

theorem value_shift (e : Env Γ) (t : Tm Γ a) (x : Point b) :
    value c (extendBy x e) (ren shift t) = value c e t := by
  rw [value_ren]; rfl

theorem value_injective {t u : Tm Γ a} (q : value c (names c) t = value c (names c) u) :
    Conv t u := by
  let s : Supply := ⟨fun _ _ => .con 0,fun _ => id⟩
  exact conv_iff.mpr (congrArg (fun x => (down a x).2 s Γ.length) q)

theorem fun_body (e : Env Γ) (t : Tm (O i :: Γ) (O i)) :
    value c e (.lam t) = make (fun x => value c (extendBy (a := O i) x e) t) := by
  let g := value c e (.lam t)
  have z : (fun x => value c (extendBy (a := O i) x e) t) = (fun x => run g x) :=
    funext fun u => (value_lam e t u).symm
  exact (congrArg make z).symm

def offer (s : Word m) (p : Fin m) (x : Tm Γ (O i)) : Tm Γ (K i) :=
  .lam (if p ∈ s then .app (.var .vz) (ren shift x) else ren shift x)

theorem value_offer (e : Env Γ) (s : Word m) (p : Fin m) (x : Tm Γ (O i)) :
    value c e (offer s p x) =
      if p ∈ s then throughAt (value c e x) else constantAt (value c e x) := by
  unfold offer
  split <;> simp only [value,eval,eval_ren,shift,extend]
  all_goals rfl

def selector (y : Var Γ (H i m)) (s : Word m) : Tm Γ (G i m) :=
  closeBlock (a := O i) m (feed (a := K i) (b := O i)
    (.var (raise (O i) m y)) (fun p => offer s p (.var (bound (O i) m p))))

def renders (e : Env Γ) (y : Var Γ (H i m)) (s : Word m) (v : Point (G i m)) :=
  gate (i := i) v = gates (host (i := i) (e y)) s

theorem selector_value (e : Env Γ) (y : Var Γ (H i m)) (s : Word m) :
    renders e y s (value c e (selector y s)) := by
  funext z
  unfold gate selector
  refine (opened (a := O i) (b := O i) e z _ (c := c)).trans ?_
  rw [feed_app]
  have h : value c (pushAll (a := O i) e z) (.var (raise (O i) m y)) = e y := raised _ _ _
  rw [h]
  apply congrArg (applyAll (a := K i) (b := O i) (m := m) (e y))
  funext p
  rw [value_offer]
  have r : value c (pushAll (a := O i) e z) (.var (bound (O i) m p)) = z p :=
    at_bound _ _ _
  rw [r]

end Matching.Callback
