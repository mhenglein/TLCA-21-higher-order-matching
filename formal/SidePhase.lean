import SideLocal

namespace Matching.Side

open Visit (Valid Route Reserve band sameΓ)
open Ground (expense)
open Matching.Callback (blockFee)
open StretchOps (count step_count)

abbrev Plan (F : Frame) (M : Nat) := Schedule (price F M) (band F M)

def Next (F : Frame) (M z : Nat) : List Nat → Prop
  | [] => True
  | _ :: rs => Plan F M z rs

/-- Enough room for every mark within this phase. At the end
the bound z is inherited by the next phase. -/
def Current (F : Frame) (M : Nat) (A : Sig) (t : Tm Γ a) (rs : List Nat) :=
  ∀ Δ (ρ : Ren Δ Γ) z d c, Old ρ → a.order ≤ 3 → blockFee a + M ≤ c →
    Reserve A M ρ t c z → Next F M z rs ∧ (rs.length ≤ d → Route M ρ t d c)

/-- After a charge, first finish the leading lambdas of the
selected argument. One restart is due at its ground body. -/
def Pending (F : Frame) (M : Nat) (t : Tm Γ a) (rs : List Nat) :=
  ∀ Δ (ρ : Ren Δ Γ) z d c, blockFee a ≤ c → count Γ + blockFee a ≤ z →
    Plan F M z rs ∧ (rs.length + 1 ≤ d → Route M ρ t d c)

variable {Γ Δ : Ctx} {a : Ty} {t : Tm Γ a} {M c d : Nat} {ρ : Ren Δ Γ}

theorem small (h : expense t ≤ c) : Route M ρ t d c := by
  induction t generalizing Δ c with
  | var | con => exact .stop rfl
  | app f x l r =>
    rw [expense] at h
    rcases Nat.le_total (expense f) (expense x) with e|e
    · exact .right e (r (Nat.max_le.mp h).2)
    · exact .left e (l (Nat.max_le.mp h).1)
  | lam t ih =>
    rw [expense] at h
    exact .lam (by omega) (ih (by omega))

end Matching.Side
