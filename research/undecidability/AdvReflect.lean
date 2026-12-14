import AdvControl

/-! At any type made solely from the data atom, the logical relation
is exactly realization by an expression independent of the observers.
A fresh data variable tests the arrow in the forward direction. -/
namespace Matching.Adversary.Arena

open Powers (Model Counts)
variable {D : Type} {L : Language D}

theorem pure_iff {n : Nat} {Γ : Ctx} {a : Ty} (ha : Pure a) {f : Family D n Γ a} :
    Good (L := L) a f ↔ ∃ v : Value D n Γ a, Data L a v ∧ ∀ w z k, f w z k = v w z := by
  induction a generalizing Γ n with
  | atom i =>
    change i = 0 at ha
    subst i
    rfl
  | arr a b p q =>
    constructor
    · intro h
      let x : Family D n (a :: Γ) a := fun _ z _ => z .vz
      have g : Good (L := L) a x := (p ha.1).mpr ⟨_,.var .vz,fun _ _ _ => rfl⟩
      have r := h (idIndex n) shift id x g
      obtain ⟨v,s,k⟩ := (q ha.2).mp r
      refine ⟨_,.lam s,?_⟩
      intro w z l
      funext y
      have m := k w (extend (a := a) y z) l
      simp only [rebase,pull_id] at m
      exact m
    · rintro ⟨v,s,k⟩
      intro m Δ ρ σ τ x h
      obtain ⟨y,u,l⟩ := (p ha.1).mp h
      apply (q ha.2).mpr
      refine ⟨_,.app (data_rebase s ρ σ) u,?_⟩
      intro w z c
      exact congr (k _ _ _) (l _ _ _)

end Matching.Adversary.Arena
