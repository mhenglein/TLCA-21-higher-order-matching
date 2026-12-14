import SideLift

namespace Matching.Side

open Ground (expense)
open Visit (size positive both_sizes Valid Route Reserve)
open Matching.Callback (Batch blockFee)
open Positive (Args fill)
open Visit (move run)
open Profile (Callback)

variable {Γ Δ : Ctx} {ρ : Ren Δ Γ} {a b : Ty} {x : Tm Γ a} {t : Tm Γ b}
  {A : Sig} {F : Frame} {M z d c : Nat}

theorem Marked.order (h : Marked ρ x t) : a.order ≤ 3 := by
  cases h with
  | @atArg b k => exact (Visit.callback b.result k).1

theorem Marked.route (h : Marked ρ x t) (p : Select x t)
    (l : Route M ρ x d (c+M)) : Route M ρ t d c := by
  cases h with
  | atArg g s => exact .mark g s (Nat.le_of_eq p.equal) l

theorem Marked.reserve (h : Marked ρ x t) (v : Valid F M A true t)
    (l : Reserve A M ρ t c z) :
    Reserve A M ρ x (c+M) z := by
  cases h with
  | atArg g s => exact l.mark v

theorem regular {t : Tm Γ (.atom i)} (p : Select x t) (l : Long t)
    (m : 3 < (initial t).order) (g : literal t = false → Good (initial t))
    (h : x ≠ spare Γ a) (w : ¬ Charged t) : ∀ Δ (ρ : Ren Δ Γ), Old ρ → Marked ρ x t := by
  intro Δ ρ j
  have e := Bool.eq_false_iff.mpr (fun k => w ⟨m,.inl k⟩)
  have c := (g e).resolve_left (Nat.not_le_of_lt m)
  have z : patch t = t := Classical.byContradiction (fun u => w ⟨m,.inr ⟨c.2,u⟩⟩)
  exact p.before j (Visit.ends (q := false) l) m c z h .stop

end Matching.Side
