import SelectorUsePick

namespace Matching.SelectorUse

open Profile (Mask Keeps full)
open Visit (size positive both_sizes)

variable {Γ Δ : Ctx} {a b : Ty} {i : Nat}

theorem atom_size {t : Tm Γ (.atom i)} (_l : Long t) (e : size t = 1) :
    (∃ x, t = .var x) ∨ (∃ j, t = .con j) := by
  cases t with
  | var => exact .inl ⟨_,rfl⟩
  | con => exact .inr ⟨_,rfl⟩
  | app f x =>
    rw [both_sizes] at e
    have := positive f
    have := positive x
    omega

/-- A form with just one head is a projection, or a constant
function returning one ambient name or one constant. -/
theorem leaf {t : Tm Γ a} (l : Long t) (e : size t = 1) :
    (∃ x, t = hold Γ a (.var x)) ∨
    (∃ j, t = hold Γ a (.con j)) ∨ ∃ p : Pick a, t = p.term Γ := by
  induction a generalizing Γ with
  | atom => exact (atom_size l e).imp_right Or.inl
  | arr a b _ ih =>
    cases l with
    | lam l =>
      rcases ih l e with ⟨x,rfl⟩|⟨j,rfl⟩|⟨p,rfl⟩
      · cases x with
        | vz => exact .inr (.inr ⟨.here,rfl⟩)
        | vs y => exact .inl ⟨y,rfl⟩
      · exact .inr (.inl ⟨j,rfl⟩)
      · exact .inr (.inr ⟨.there p,rfl⟩)

theorem hold_app (x : Tm Γ (.atom b.result)) (u : Tm Γ a) :
    Conv (.app (hold Γ (a ⇒ b) x) u) (hold Γ b x) := by
  refine (Conv.beta _ u).trans ?_
  erw [sub_hold,sub_ren]
  exact (congrArg (hold Γ b) (sub_id x)).symm ▸ Conv.refl _

theorem here_app (x : Tm Γ (.atom b.result)) :
    Conv (.app (Pick.term Γ (.here (b := b))) x) (hold Γ b x) := by
  refine (Conv.beta _ x).trans ?_
  rw [sub_hold]
  exact .refl _

theorem there_app (p : Pick b) (x : Tm Γ a) :
    Conv (.app ((Pick.there p).term Γ) x) (p.term Γ) := by
  refine (Conv.beta _ x).trans ?_
  rw [sub_term]
  exact .refl _

end Matching.SelectorUse
