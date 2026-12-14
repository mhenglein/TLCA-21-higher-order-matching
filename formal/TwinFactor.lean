import TwinEarly

namespace Matching.Twin.GroundProbe

open Examples
open Counting (D R)
open Choice (Duo Want)

variable {Γ : Ctx} {a : Ty} {e f : Assignment Marks Γ}

def Piece (t : Tm Γ a) := (∃ i, a = .atom i) ∨ Thin t

/-- The template can see ground samples with arbitrary dependencies.
Every other slot must draw its free functions from the original three. -/
def Factors (t : Tm Γ a) :=
  ∃ (Δ : Ctx) (u : Tm Δ a) (σ : Sub Δ Γ),
    (∀ {c} (i : Var Δ c), Piece (σ i)) ∧ Conv t (sub σ u)

theorem Thin.factor {t : Tm Γ a} (h : Thin t) : Factors t := by
  let σ : Sub [a] Γ := fun {c} j => by
    cases j with
    | vz => exact t
    | vs i => cases i
  refine ⟨[a],.var .vz,σ,?_,.refl _⟩
  intro _ j
  cases j with
  | vz => exact .inr h
  | vs i => cases i

theorem Factors.stable {t : Tm Γ a} (p : Factors t) (k : Window e f) :
    Stable a (eval muted e t) (eval muted f t) := by
  obtain ⟨Δ,u,σ,w,l⟩ := p
  rw [l.semantic muted e,l.semantic muted f,eval_sub,eval_sub]
  intro b
  apply transfer
  intro c j
  rcases w j with ⟨i,rfl⟩|h
  · exact fun v => False.elim (clean (σ j) e k.left v)
  · exact h.stable k b

theorem live {t : Tm Γ a} (p : ¬ Factors t) :
    ∃ k ∈ Live.refs t, 3 ≤ k := by
  apply Classical.byContradiction
  exact fun h => p (Thin.factor (fun k l => Nat.lt_of_not_ge (fun v => h ⟨k,l,v⟩)))

end Matching.Twin.GroundProbe
