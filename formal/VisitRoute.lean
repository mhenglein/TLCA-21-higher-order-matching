import VisitChild

namespace Matching.Visit

open Saturation (Form)
open StretchOps (Context Scale Alphabet scaled_head count step_count)
open Ground (expense)

open Positive (Args)
open Profile (Callback)

/-- A path attaining the maximum number of function binders.
The credit c pays for lambdas. A marked child earns M further
units. A restart can refresh the context and the credit at
a ground body, spending one of the d restarts. -/
inductive Route (M : Nat) : {Γ Δ : Ctx} → Ren Γ Δ → {a : Ty} → Tm Δ a → Nat → Nat → Prop
  | stop {Γ Δ a d c} {ρ : Ren Γ Δ} {t : Tm Δ a} :
      expense t = 0 → Route M ρ t d c
  | left {Γ Δ a b d c} {ρ : Ren Γ Δ} {f : Tm Δ (a ⇒ b)} {t : Tm Δ a} :
      expense t ≤ expense f → Route M ρ f d c → Route M ρ (.app f t) d c
  | right {Γ Δ a b d c} {ρ : Ren Γ Δ} {f : Tm Δ (a ⇒ b)} {t : Tm Δ a} :
      expense f ≤ expense t → Route M ρ t d c → Route M ρ (.app f t) d c
  | lam {Γ Δ a b d c} {ρ : Ren Γ Δ} {t : Tm (a :: Δ) b} :
      Ground.charge a ≤ c → Route M (fun j => .vs (ρ j)) t d (c - Ground.charge a) →
      Route M ρ (.lam t) d c
  | mark {Γ Δ b k d c} {ρ : Ren Γ Δ} (g : Tm Γ (Callback b.result k ⇒ b)) (s : Args Γ b)
      {x : Tm Δ (Callback b.result k)} :
      expense (run ρ g s x) ≤ expense x → Route M ρ x d (c+M) →
      Route M ρ (run ρ g s x) d c
  | restart {Γ Δ i d c} {ρ : Ren Γ Δ} {t : Tm Δ (.atom i)} :
      Route M sameΓ t d M → Route M ρ t (d+1) c

def band (F : Frame) (M z : Nat) := z + M + cap F M z * M

def bound (F : Frame) (M : Nat) : Nat → Nat → Nat
  | 0, z => z
  | d+1, z => bound F M d (band F M z)

theorem start_le (F : Frame) (M d z : Nat) : z ≤ bound F M d z := by
  induction d generalizing z with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (ih _)

end Matching.Visit
