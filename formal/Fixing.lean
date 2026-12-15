import Universal

/-! Remove the abstract parameters by closed substitutions.
    A single interpretation of each symbol works even for open input
    maps whose eventual substitutions may use those same symbols. -/
namespace Matching.Parameter
open Relabel Switch
variable {Γ : Ctx} {a b c : Ty} {i : Nat}

def interp (F : Image) : Constants Tree := fun a n => den rigid (F a n)

theorem mapped (F : Image) (t : Tm Γ a) (e : Assignment Tree Γ) :
    eval rigid e (map F t) = eval (interp F) e t := by
  induction t with
  | var => rfl
  | @con Γ a r =>
    rw [map,eval_sub,eval]
    have h : (fun {b} (j : Var [] b) => eval rigid e (empty j)) = @reflectVars [] := by
      funext _ j; cases j
    rw [h]; rfl
  | app _ _ l r => simp only [map,eval,l,r]
  | lam _ h => exact funext fun x => h (extend x e)

theorem mapped_den (F : Image) (t : Tm [] a) : den rigid (map F t) = den (interp F) t :=
  mapped _ _ _

def update (F : Image) (s : Key) (u : Tm [] s.1) : Image := fun d n =>
  if h : s.1 = d then
    if s.2 = n then h ▸ u else F d n
  else F d n

theorem meaning (F : Image) (s : Key) (u : Tm [] s.1) :
    interp (update F s u) = set (interp F) s (den rigid u) := by
  funext d n
  by_cases e : s.1 = d
  · subst d
    by_cases h : s.2 = n <;> simp only [interp,update,set,h,↓reduceDIte,↓reduceIte]
  · simp only [interp,update,set,dite_eq_right e]

theorem apply_slot (F : Image) (s : Key) (u : Tm [] s.1)
    (r : Tm [] (.atom i ⇒ c)) :
    Conv (feed (map F (abstractOne s r)) u) (map (update F s u) r) := by
  apply sufficient
  funext x
  unfold feed
  rw [evaluates,mapped_den,mapped_den,meaning,← at_arg]
  simp only [den,useArg,eval,eval_ren,extend,shift]

def Fixes (K : Sig) (F : Image) := ∀ a n, (a,n) ∉ K → F a n = .con n

theorem extend_fix {K : Sig} {F : Image} (h : Fixes K F) (s : Key) (u : Tm [] s.1) :
    Fixes (s :: K) (update F s u) := by
  intro d n p
  have e := h d n (fun m => p (List.mem_cons_of_mem _ m))
  by_cases k : s.1 = d
  · have q : s.2 ≠ n := fun z => p (List.mem_cons.mpr (Or.inl (Prod.ext k z).symm))
    simp only [update,dite_eq_left k,ite_eq_right q,e]
  · simp only [update,dite_eq_right k,e]

theorem specialize_all (K : Sig) (r : Tm [] (.atom i ⇒ c))
    (h : Solvable (Factor.decoder (abstractAll K r))) :
    ∃ F : Image, Fixes K F ∧ Solvable (Factor.decoder (map F r)) := by
  induction K generalizing c with
  | nil =>
    let F : Image := fun _ n => .con n
    have e : interp F = rigid := by funext d n; rfl
    have q : Conv (map F r) r := sufficient (by rw [mapped_den,e])
    obtain ⟨g,m⟩ := (Factor.decoded r).mp h
    refine ⟨F,fun _ _ _ => rfl,(Factor.decoded _).mpr ⟨g,?_⟩⟩
    exact (Conv.lam (Conv.app (.refl _) (Conv.app (q.rename shift) (.refl _)))).trans m
  | cons s K ih =>
    obtain ⟨F,p,u⟩ := ih (abstractOne s r) h
    obtain ⟨v,q⟩ := reduce (needed u)
    have l := apply_slot F s v r
    obtain ⟨g,m⟩ := (Factor.decoded _).mp (enough q)
    refine ⟨update F s v,extend_fix p s v,(Factor.decoded _).mpr ⟨g,?_⟩⟩
    exact (Conv.lam (Conv.app (.refl _) (Conv.app (l.symm.rename shift) (.refl _)))).trans m

end Matching.Parameter
