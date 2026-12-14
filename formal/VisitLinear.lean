import VisitRecall

namespace Matching.Visit

open Matching.Callback (blockFee InRange Limited range_cons)
open Ground (expense)

variable {Γ : Ctx} {M : Nat} {A : Sig} {a : Ty}

def Counted (M : Nat) (t : Tm Γ a) :=
  ∀ {Δ} (ρ : Ren Δ Γ) {c d}, blockFee a ≤ c → size t ≤ d → Route M ρ t d c

def CountedHead (M : Nat) (t : Tm Γ a) :=
  ∀ {Δ} (ρ : Ren Δ Γ) {d}, size t ≤ d+1 → Route M ρ t d M

/-- A control bound for trials that admit a short answer. -/
theorem linear (s : Matching.Callback.Symbols M A) (t : Tm Γ a) (p : InRange M Γ)
    (g : Uses A t) :
    (Long t → Limited M a → Counted M t) ∧
    (Head t → Limited M a ∧ CountedHead M t) := by
  induction t with
  | var j => exact ⟨by intro _ _ _ _ _ _ _ _; exact .stop rfl,
    fun _ => ⟨p _ j.mem,by intro _ _ _ _; exact .stop rfl⟩⟩
  | con j => exact ⟨by intro _ _ _ _ _ _ _ _; exact .stop rfl,
    fun _ => ⟨s _ _ g,by intro _ _ _ _; exact .stop rfl⟩⟩
  | @lam a Γ b t ih =>
    refine ⟨?_,by intro l; cases l⟩
    intro l z Δ ρ c d w n
    cases l with
    | lam l =>
      change blockFee b + Ground.charge a ≤ c at w
      exact .lam (by omega) ((ih (range_cons p z.2.1) g).1 l z.2.2 _ (by omega) n)
  | @app Γ a b f t ih iu =>
    have aux (l : Head (.app f t)) : Limited M b ∧ CountedHead M (.app f t) := by
      cases l with
      | app h e =>
        obtain ⟨u,y⟩ := (ih p g.1).2 h
        refine ⟨u.2.2,?_⟩
        intro Δ ρ d v
        rw [both_sizes] at v
        rcases Nat.le_total (expense t) (expense f) with k|k
        · exact .left k (y _ (by omega))
        · have x := positive f
          exact .right k ((iu p g.2).1 e u.2.1 _ u.1 (by omega))
    refine ⟨?_,aux⟩
    intro l _ Δ ρ c d _ v
    cases l with
    | base h =>
      have := positive (.app f t)
      cases d with
      | zero => omega
      | succ d => exact .restart ((aux h).2 _ v)

end Matching.Visit
