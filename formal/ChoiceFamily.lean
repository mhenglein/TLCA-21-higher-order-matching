import ChoiceApply

/-! Reduction to one child or to cheaper residual problems for
the children. The application to a size bound uses the corresponding
induction hypothesis on those cheaper problems. -/
namespace Matching.Choice

variable {I : Type} {A B : Ty}

def results (l : List (Case I A B)) (s : I → Tm [] B) := l.map (fun c => c.read s)
def alone (l : List (Case I A B)) (i : I) (u : Tm [] B) := l.map (fun c => c.bare i u)

variable [DecidableEq I]

theorem covered (l : List (Case I A B)) : Covered A mean (results l) (alone l) := by
  intro s i
  induction l with
  | nil => exact ⟨[],(by intro _ m; cases m),fun _ => rfl,fun _ => rfl⟩
  | cons c l ih =>
    obtain ⟨k,r,h,q⟩ := ih
    obtain ⟨j,y,u,v⟩ := c.job s i
    refine ⟨j :: k,?_,?_,?_⟩
    · intro z m
      rcases List.mem_cons.mp m with rfl | b
      · exact y
      · exact r _ b
    · intro w; exact congr (congrArg List.cons (u w)) (h w)
    · intro w; exact congr (congrArg List.cons (v w)) (q w)

theorem child (l : List (Case I A B)) (s : I → Tm [] B) (i : I)
    (h : alone l i (s i) ≠ results l s) :
    ∃ rs : List (Row B), Ready rs ∧
      cost (mean (s i)) rs < total (results l s) ∧
      ∀ v, Same (mean (s i)) (mean v) rs ↔ results l s = results l (edit s i v) := by
  obtain ⟨k,r,y,z⟩ := covered l s i
  have e := y (s i)
  rw [unchanged] at e
  rcases reduce r with p | ⟨rs,q,a,b⟩
  · exact False.elim (h ((z _).trans ((remove _ p _).symm.trans e.symm)))
  · refine ⟨rs,q,by rw [e,sum]; exact a _,?_⟩
    intro v
    rw [b,same_see,e,y]

theorem shrink (l : List (Case I A B)) (s : I → Tm [] B) (xs : List I)
    (all : ∀ i, i ∈ xs) {small : Tm [] B → Prop}
    (p : SmallerCases mean small (total (results l s))) :
    (∃ i, alone l i (s i) = results l s) ∨
    ∃ t, results l t = results l s ∧ ∀ i, small (t i) := by
  rcases simultaneous s xs (covered l) p with ⟨i,_,h⟩ | ⟨t,e,q,_⟩
  · exact .inl ⟨_,h⟩
  · exact .inr ⟨t,e,fun i => q i (all i)⟩

end Matching.Choice
