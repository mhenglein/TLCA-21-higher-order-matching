import VisitHeads

namespace Matching.Visit

open Profile
open Saturation (Form)

open Star (U)

variable {Γ Δ : Ctx} {A : Sig} {i k : Nat}

theorem compress {v : Tm Γ (Callback i k)} (l : Long v) (g : Uses A v) :
    Small A (size v) (plug i k v) := by
  induction k with
  | zero => exact ⟨_,.refl _,l,g,Nat.le_refl _⟩
  | succ k ih =>
    change Long (a := U i ⇒ Callback i k) v at l
    cases l with
    | lam l =>
      rename_i t
      let u : Tm Γ (U i) := .lam (.var .vz)
      have s : Simple (single u) := by
        intro _ j
        cases j with
        | vz => exact .inr (.identity i)
        | vs => exact .inl ⟨_,rfl⟩
      obtain ⟨w,q,m,b,c⟩ := (simple_term t g _ s).1 l
      obtain ⟨y,r,e,f,z⟩ := ih m b
      exact ⟨y,(plug_conv (k := k) ((Conv.beta t u).trans q)).trans r,e,f,Nat.le_trans z c⟩

theorem shrink {t : Tm Γ (Callback i k)} (l : Long t) (g : Uses A t) :
    Small A (size t) (.app (defaultRelay i k) t) := by
  obtain ⟨y,r,e,f,z⟩ := compress l g
  have b : Conv (.app (defaultRelay i k) t) (plug i k t) := by
    unfold defaultRelay
    refine (Conv.beta _ _).trans ?_
    rw [plug_sub]
    exact .refl _
  exact ⟨_,b.trans r,e,f,z⟩

theorem substitute_default (σ : Sub Γ Δ) :
    sub σ (defaultRelay i k) = defaultRelay i k := by
  simp only [defaultRelay,sub,plug_sub]
  rfl

end Matching.Visit
