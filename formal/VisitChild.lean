import VisitValid

namespace Matching.Visit

open Saturation (Form)
open StretchOps (Context Scale Alphabet scaled_head count step_count)
open Ground (expense)

open Positive (Args fill)

variable {Γ Δ : Ctx} {a b : Ty} {q : Bool} {F : Frame} {M : Nat} {A : Sig}
  {ρ : Ren Γ Δ} {g : Tm Γ (a ⇒ b)} {s : Args Γ b} {x : Tm Δ a}

theorem Valid.atHead (z : Args Δ b) (f : Tm Δ b) (h : Valid F M A q (fill z f)) :
    Valid F M A false f := by
  induction z generalizing q with
  | stop =>
    cases q
    · exact h
    · have u : Long _ := h.form
      cases u with
      | base v =>
        refine ⟨h.symbols,h.context,h.scale,v,h.use,?_⟩
        exact fun w l y p => h.min w (Long.base l) y p
  | more _ _ ih => exact (ih _ h).left

theorem Valid.argument (h : Valid F M A q (run ρ g s x)) :
    Valid F M A true x :=
  (h.atHead (move ρ s) (.app (ren ρ g) x)).right

theorem less_arg (ρ : Ren Γ Δ) (g : Tm Γ (a ⇒ b)) (s : Args Γ b)
    (x : Tm Δ a) : expense x ≤ expense (run ρ g s x) := by
  have m {c : Ty} (z : Args Δ c) (t : Tm Δ c) : expense t ≤ expense (fill z t) := by
    induction z with
    | stop => exact Nat.le_refl _
    | more u r ih => exact Nat.le_trans (Nat.le_max_left _ _) (ih (.app t u))
  exact Nat.le_trans (Nat.le_max_right _ _) (m (move ρ s) (.app (ren ρ g) x))

end Matching.Visit
