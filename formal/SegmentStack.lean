import SegmentAnd

namespace Matching.Segment

open Matching.Examples (A)
open Loft.Limit (D J S K Y)
open Profile (Mask Keeps full enable left)

variable {Γ Δ Ξ : Ctx} {a : Ty} {n j : Nat}

/-- n+1 calls to c at argument depths j through j+n. At a disabled
depth supply C₀. With every depth enabled only variable heads remain
provided c itself is a variable. -/
def stack (m : Mask) : {Γ : Ctx} → Nat → Nat → Tm Γ Y → Tm Γ J → Tm Γ A
  | _, 0, j, c, W =>
      .app (if m j then c else gate false) (.lam (endAt W))
  | _, n+1, j, c, W =>
      .app (if m j then c else gate false)
        (.lam (stack m n (j+1) (ren shift c) (carry W)))

def allOn (m : Mask) : Nat → Nat → Bool
  | 0, j => m j
  | n+1, j => m j && allOn m n (j+1)

theorem stack_sub (m : Mask) (n j : Nat) (c : Tm Γ Y) (W : Tm Γ J) (σ : Sub Γ Δ) :
    sub σ (stack m n j c W) = stack m n j (sub σ c) (sub σ W) := by
  induction n generalizing j Γ Δ with
  | zero => simp only [stack,sub,apply_ite (fun t => sub σ t),closed_gate,end_sub]
  | succ n ih =>
    simp only [stack,sub,apply_ite (fun t => sub σ t),closed_gate,ih,carry_sub,raised]

theorem long (n j : Nat) (x : Var Γ Y) {W : Tm Γ J} (l : Long W) :
    Long (stack full n j (.var x) W) := by
  induction n generalizing Γ j with
  | zero => exact .base (.app (.var x) (.lam (end_long l)))
  | succ _ ih => exact .base (.app (.var x) (.lam (ih _ _ (carry_long l))))

theorem read (m : Mask) (n j : Nat) (W : Tm Γ J) :
    Conv (stack m n j (gate true) W) (.app (bit (allOn m n j)) W) := by
  have h {Γ : Ctx} (t : Nat) :
      (if m t then (gate (Γ := Γ) true) else gate false) = gate (m t) := by
    cases m t <;> rfl
  induction n generalizing j Γ with
  | zero =>
    rw [stack,h,allOn]
    have p := meet (m j) true W
    rw [Bool.and_true] at p
    exact (Conv.app (.refl _) (.lam (finish W))).trans p
  | succ n ih =>
    rw [stack,h,allOn,move]
    exact (Conv.app (.refl _) (.lam (ih _ _))).trans (meet _ _ W)

end Matching.Segment
