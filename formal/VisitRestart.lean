import VisitCeiling

namespace Matching.Visit

open Saturation (Form)
open StretchOps (Context Scale Alphabet scaled_head count step_count)
open Ground (expense)

variable {Γ Δ : Ctx} {a b : Ty} {q : Bool} {F : Frame} {M d c z : Nat} {A : Sig}
  {ρ : Ren Γ Δ} {t : Tm Δ a} {f : Tm Δ (a ⇒ b)}

theorem Route.width (h : @Route M Γ Δ (@ρ) a t d c) (v : Valid F M A q t)
    (e : Reserve A M ρ t c z) :
    count Δ + expense t ≤ bound F M d z := by
  induction h generalizing z q with
  | stop k =>
    rw [k,Nat.add_zero]
    exact Nat.le_trans e.room (start_le _ _ _ _)
  | left l _ ih =>
    rw [expense,Nat.max_eq_left l]
    exact ih v.left e.left
  | right l _ ih =>
    rw [expense,Nat.max_eq_right l]
    exact ih v.right e.right
  | lam k _ ih =>
    have p := ih v.lam (e.enter k)
    rw [step_count] at p
    rw [expense]
    omega
  | mark g s k _ ih =>
    exact Nat.le_trans (Nat.add_le_add_left k _) (ih v.argument (e.mark v))
  | restart _ ih =>
    rw [bound]
    exact ih v (v.reserve e.room)

/-- Ground variables cost nothing. Only one path witnessing
the maximum number of function binders needs a certificate. -/
theorem width_at {w : Tm Δ (.atom i)} (h : Route M sameΓ w d M)
    (v : Valid F M A true w) :
    count Δ + expense w ≤ bound F M (d+1) (count Δ) :=
  h.width v (v.reserve (Nat.le_refl _))

end Matching.Visit
