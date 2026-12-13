import Factor
import Constructor

/-! A ground variable used only in a middle branch. No replacement
    of the typed constants by closed terms can expose this variable
    at the root of the long form. -/
namespace Matching.Middle

open Examples Counting Relabel Cellular

def fork (x y : Tm Γ A) : Tm Γ A := .app (.app (.con 3 : Tm _ Binary) x) y

def target : Tm [] Counting.D := .lam (fork (.con 0) (fork (.var .vz) (.con 0)))

theorem selects_two (t : Tm [] Binary) :
    (∃ b, ∀ x y, run t nil x y = b) ∨
    (∀ x y, run t nil x y = x) ∨ (∀ x y, run t nil x y = y) := by
  have e : Selects (I := Bool) (fun v => run t nil (v false) (v true)) :=
    (run_real t nil).routed constants _ (coordinates false) _ (coordinates true)
  rcases e with ⟨b,m⟩ | ⟨j,m⟩
  · exact Or.inl ⟨b,fun x y => m (fun k => if k then y else x)⟩
  · cases j
    · exact Or.inr (Or.inl fun x y => m (fun k => if k then y else x))
    · exact Or.inr (Or.inr fun x y => m (fun k => if k then y else x))

theorem constant (t : Tm [] Binary) (d : Bool) :
    run t nil d (run t nil false d) = run t nil d (run t nil true d) := by
  rcases selects_two t with ⟨b,m⟩ | m | m
  · exact (m _ _).trans (m _ _).symm
  · exact (m _ _).trans (m _ _).symm
  · exact (m _ _).trans ((m _ _).trans ((m _ _).symm.trans (m _ _).symm))

theorem closed {a : Ty} {Γ : Ctx} (t : Tm [] a) (e : Assignment Bits Γ) :
    eval off e (sub empty t) = run t nil := by
  rw [eval_sub]
  have h : (fun {b} (x : Var [] b) => eval off e (empty x)) = @raw [] nil :=
    by funext _ i; cases i
  rw [h]; rfl

theorem equal (F : Image) : run (map F target) nil false = run (map F target) nil true := by
  simp only [run,target,fork,map,eval,closed,extend]
  exact constant (F Binary 3) (run (F A 0) nil)

theorem hidden (F : Image) : ¬ Conv (map F target) (ident A []) := by
  intro h
  have e := h.semantic off (raw nil)
  exact Bool.false_ne_true ((congrFun e false).symm.trans ((equal F).trans (congrFun e true)))

theorem no_decoder (F : Image) : ¬ Solvable (Factor.decoder (map F target)) := by
  intro s
  obtain ⟨k,h⟩ := (Factor.decoded _).mp s
  have e := h.semantic off (raw nil)
  have a := congrFun e false
  have b := congrFun e true
  simp only [Factor.comp,eval,eval_ren,extend,shift] at a b
  exact Bool.false_ne_true (a.symm.trans ((congrArg (run k nil) (equal F)).trans b))

theorem flat (F : Image) (p : terminal (nf (map F target)) = true) :
    ∃ n, Conv (map F target) (.lam (.con n)) := by
  obtain ⟨u,h,l,e⟩ := normal_exists (map F target)
  rw [← e] at p
  cases l with
  | lam l =>
    cases l with
    | base k =>
      cases k with
      | var j =>
        cases j with
        | vz => exact False.elim (hidden F h)
        | vs j => cases j
      | con n => exact ⟨n,h⟩
      | app => cases p

/-- Interpret J by disjunction and d by false. -/
def join : Constants Bits
  | (.atom 0 ⇒ .atom 0 ⇒ .atom 0), 3 => fun x y => x || y
  | a, _ => zero a

theorem no_pointwise (F : Image) (p : terminal (nf (map F target)) = true)
    (f : Tm [] Counting.D) : ¬ Conv (composite f (map F target)) target := by
  intro h
  obtain ⟨n,q⟩ := flat F p
  have h' : Conv (composite f (.lam (.con n) : Tm [] Counting.D)) target :=
    (Conv.lam (Conv.app (.refl _) (Conv.app (q.symm.rename shift) (.refl _)))).trans h
  have e := h'.semantic join (raw nil)
  have a := congrFun e false
  have b := congrFun e true
  simp only [composite,eval,eval_ren,extend,shift] at a b
  exact Bool.false_ne_true (a.symm.trans b)

end Matching.Middle
