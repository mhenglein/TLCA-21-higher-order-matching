import Factor

/-! Replace a rigid symbol by a parameter. The equality proof uses
    the full function-space model with syntax trees as ground values.
    The input map is closed and does not use the chosen symbol. -/
namespace Matching.Parameter
open Factor

abbrev Key := Ty × Nat
variable {Γ Δ : Ctx} {a b c : Ty}

/-- Replace exactly this typed symbol by the indicated variable. -/
def insert (s : Key) {Γ Δ : Ctx} {a : Ty} (x : Var Δ s.1) (ρ : Ren Γ Δ) :
    Tm Γ a → Tm Δ a
  | .var y => .var (ρ y)
  | @Tm.con _ d n =>
    if h : s.1 = d then
      if s.2 = n then .var (h ▸ x) else .con n
    else .con n
  | .app f v => .app (insert s x ρ f) (insert s x ρ v)
  | .lam t => .lam (insert s (.vs x) (rlift ρ) t)

def vac : Ren [] Γ := fun j => nomatch j

def abstractOne (s : Key) (t : Tm [] (a ⇒ c)) : Tm [] (a ⇒ s.1 ⇒ c) :=
  .lam (.lam (.app (insert s .vz vac t) (.var (.vs .vz))))

theorem retained (s : Key) (x : Var Δ s.1) (ρ : Ren Γ Δ) (t : Tm Γ a)
    {k : Key} (h : k ∈ symbols (insert s x ρ t)) : k ∈ symbols t ∧ k ≠ s := by
  induction t generalizing Δ with
  | var => cases h
  | @con Γ d n =>
    simp only [insert] at h
    split at h
    · next p =>
      split at h
      · cases h
      · next q =>
        refine ⟨h,?_⟩
        exact fun e => q (congrArg Prod.snd (e.symm.trans (List.mem_singleton.mp h)))
    · next p =>
      exact ⟨h,fun e => p (congrArg Prod.fst (e.symm.trans (List.mem_singleton.mp h)))⟩
  | app f v l r =>
    rcases List.mem_append.mp h with m | m
    · exact (l _ _ m).imp_left (List.mem_append_left _)
    · exact (r _ _ m).imp_left (List.mem_append_right _)
  | lam t ih => exact ih _ _ h

def set (C : Constants Tree) (s : Key) (v : Obj s.1) : Constants Tree := fun d n =>
  if h : s.1 = d then
    if s.2 = n then h ▸ v else C d n
  else C d n

abbrev assign := set rigid

theorem interpret (C : Constants Tree) (s : Key) (x : Var Δ s.1) (ρ : Ren Γ Δ)
    (t : Tm Γ a) (e : Assignment Tree Δ) :
    eval C e (insert s x ρ t) = eval (set C s (e x)) (fun j => e (ρ j)) t := by
  induction t generalizing Δ with
  | var => rfl
  | @con Γ d n =>
    by_cases h : s.1 = d
    · subst d
      by_cases m : s.2 = n <;> simp only [eval,insert,set,m,dite_eq_left,↓reduceIte]
    · simp only [insert,eval,set,dite_eq_right h]
  | app f v l r => simp only [insert,eval,l,r]
  | @lam d Γ b t ih =>
    funext v
    have h := ih (.vs x) (rlift ρ) (extend v e)
    have q : (fun {a} (j : Var (d :: Γ) a) => extend v e (rlift ρ j)) =
        @extend Γ d Tree v (fun j => e (ρ j)) := by funext _ j; cases j <;> rfl
    rw [q] at h
    exact h

def den (C : Constants Tree) (t : Tm [] a) := eval C reflectVars t

theorem at_arg (C : Constants Tree) (s : Key) (f : Tm [] (a ⇒ c)) (x : Obj a) (v : Obj s.1) :
    den C (abstractOne s f) x v = den (set C s v) f x := by
  simp only [den,abstractOne,eval,interpret,extend]
  have e : (fun {b} (j : Var [] b) =>
      @extend [a] s.1 Tree v (extend x reflectVars) b (vac j)) = @reflectVars [] := by
    funext _ j; cases j
  exact congrArg (fun u : Assignment Tree [] => eval (set C s v) u f x) e

theorem unchanged (s : Key) (v : Obj s.1) (t : Tm Γ a) (h : s ∉ symbols t)
    (e : Assignment Tree Γ) : eval (assign s v) e t = eval rigid e t := by
  induction t with
  | var => rfl
  | @con Γ d n =>
    by_cases l : s.1 = d
    · have p : s.2 ≠ n := fun q => h (List.mem_singleton.mpr (Prod.ext l q))
      simp only [eval,assign,set,dite_eq_left l,ite_eq_right p]
    · simp only [eval,assign,set,dite_eq_right l]
  | app f u l r =>
    rw [eval,eval,l (fun p => h (List.mem_append_left _ p)),r (fun p => h (List.mem_append_right _ p))]
  | lam _ ih => exact funext fun x => ih h (extend x e)

end Matching.Parameter
