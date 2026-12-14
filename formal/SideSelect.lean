import SideAlter

namespace Matching.Side

open Ground (expense)
open Visit (size positive both_sizes Valid Route Reserve)
open Matching.Callback (Batch blockFee)

/-- A maximal-cost argument of a variable or constant head. -/
inductive Select (x : Tm Γ a) : {b : Ty} → Tm Γ b → Prop
  | right {b} {f : Tm Γ (a ⇒ b)} :
      expense f ≤ expense x → Select x (.app f x)
  | left {b c} {f : Tm Γ (b ⇒ c)} {t : Tm Γ b} :
      Select x f → expense t ≤ expense f → Select x (.app f t)

variable {Γ Δ : Ctx} {a b : Ty} {x : Tm Γ a} {t : Tm Γ b} {ρ : Ren Δ Γ}
  {q : Bool} {A : Sig} {M c d z : Nat}

theorem select {M : Nat} (h : Head t) (e : M < expense t) : ∃ a, ∃ x : Tm Γ a, Select x t := by
  induction t with
  | var | con => exact False.elim (Nat.not_lt_zero _ e)
  | lam => cases h
  | app f u ih _ =>
    rw [expense] at e
    rcases Nat.le_total (expense f) (expense u) with k|k
    · exact ⟨_,_,.right k⟩
    · obtain ⟨a,x,p⟩ := ih (Visit.parts (q := false) h).1 (by omega)
      exact ⟨a,x,.left p k⟩

theorem Select.equal (p : Select x t) : expense t = expense x := by
  induction p with
  | right h => exact Nat.max_eq_right h
  | left _ h ih => exact (Nat.max_eq_left h).trans ih

theorem Select.size (p : Select x t) : Visit.size x < Visit.size t := by
  induction p with
  | @right b f h => exact Nat.lt_add_of_pos_left (positive f)
  | left _ _ ih => exact Nat.lt_of_lt_of_le ih (Nat.le_add_right _ _)

theorem Select.route (p : Select x t) (h : Route M ρ x d c) : Route M ρ t d c := by
  induction p with
  | right k => exact .right k h
  | left _ k ih => exact .left k ih

theorem Select.reserve (p : Select x t) (h : Reserve A M ρ t c z) :
    Reserve A M ρ x c z := by
  induction p with
  | right => exact h.right
  | left _ _ ih => exact ih h.left

theorem Select.valid {F : Frame} (p : Select x t) (h : Valid F M A q t) :
    Valid F M A true x := by
  induction p generalizing q with
  | right => exact h.right
  | left _ _ ih => exact ih h.left

end Matching.Side
