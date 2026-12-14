import StretchDiscount

namespace Matching.StretchOps

open Callback
open CompleteHead (Cmp Rates charge cmp_ap)

variable {Γ : Ctx} {a b : Ty} {R : Plan Γ} {r s : Rates Γ} {B : Labels Γ}
  {n j : Nat} {q : Bool} {f g : Tm Γ (a ⇒ b)} {t u : Tm Γ a}

theorem hit_app (h : Hit B R j n (.app f t)) (l : Long t) :
    (j = n ∧ hard B R f = true ∧ atom b = true) ∨
    Hit B R j n f ∨ Hit B R j (n + (stops B f).toNat) t := by
  rcases h with ⟨p,h,k⟩ | ⟨p,h,k⟩
  · exact .inr (.inl (.inl ⟨p,h,k⟩))
  · change j < n + max (cuts B f) (cuts B t + (stops B f).toNat) at h
    by_cases eq : j = n ∧ hard B R f = true
    · exact .inl ⟨eq.1,eq.2,k eq.1 eq.2⟩
    right
    by_cases e : j < n + cuts B f
    · exact .inl (.inr ⟨p,e,fun r s => False.elim (eq ⟨r,s⟩)⟩)
    have last : j < n + (stops B f).toNat + cuts B t := by omega
    by_cases step : n + (stops B f).toNat ≤ j
    · exact .inr (hit_of_long l step last)
    · left; left
      cases v : stops B f with
      | false => rw [v,Bool.toNat_false] at step; omega
      | true =>
        rw [v,Bool.toNat_true] at step
        obtain rfl : j = n := by omega
        exact ⟨rfl,rfl,Bool.eq_false_iff.mpr (fun x => eq ⟨rfl,x⟩)⟩

theorem finish_lt (h : Cmp 1 b (charge r (.app g u)) (charge s (.app f t)) ∨
    (j = n ∧ q = true ∧ atom b = true)) :
    Cmp 1 b (charge r (finish (some j) n q (.app g u))) (charge s (.app f t)) := by
  cases b with
  | arr => exact h.elim id (by rintro ⟨_,_,e⟩; cases e)
  | atom =>
    rw [finish]
    split
    · exact bright_app f t s
    · next ne => exact h.elim id (fun ⟨e,g,_⟩ => False.elim (ne ⟨congrArg some e,g⟩))

end Matching.StretchOps
