import SideNames

namespace Matching.Side

open Visit (size positive both_sizes)
open Ground (expense)
open Matching.Callback (blockFee)

/-- Among terms with the same head count, prefer more serial-zero constants. -/
def weight : {Γ : Ctx} → {a : Ty} → Tm Γ a → Nat
  | _, _, .var _ => 1
  | _, _, .con j => if j = 0 then 0 else 1
  | _, _, .app f t => weight f + weight t
  | _, _, .lam t => weight t

def Drops (t u : Tm Γ a) :=
  size u < size t ∨ (size u = size t ∧ weight u < weight t)

variable {Γ : Ctx} {a b : Ty} {f g : Tm Γ (a ⇒ b)} {t u : Tm Γ a}

theorem fee (Γ : Ctx) (a : Ty) : expense (spare Γ a) = blockFee a := by
  induction a generalizing Γ with
  | atom => rfl
  | arr a b _ ih => exact congrArg (· + Ground.charge a) (ih _)

theorem zero (Γ : Ctx) (a : Ty) : weight (spare Γ a) = 0 := by
  induction a generalizing Γ with
  | atom => rfl
  | arr _ _ _ ih => exact ih _

theorem lower (h : Long t) (e : t ≠ spare Γ a) : Drops t (spare Γ a) := by
  induction a generalizing Γ with
  | arr a b _ ih =>
    cases h with
    | lam p => exact ih p (fun w => e (congrArg Tm.lam w))
  | atom i =>
    cases t with
    | var j => exact .inr ⟨rfl,Nat.zero_lt_succ _⟩
    | con j =>
      cases j with
      | zero => exact False.elim (e rfl)
      | succ => exact .inr ⟨rfl,Nat.zero_lt_succ _⟩
    | app f u =>
      left
      rw [both_sizes]
      change 1 < _
      have := positive f
      have := positive u
      omega

theorem Drops.left (h : Drops f g) (t : Tm Γ a) : Drops (.app f t) (.app g t) := by
  simp only [Drops,both_sizes,weight] at h ⊢
  omega

theorem Drops.right (h : Drops t u) (f : Tm Γ (a ⇒ b)) : Drops (.app f t) (.app f u) := by
  simp only [Drops,both_sizes,weight] at h ⊢
  omega

theorem Drops.both (h : Drops f g) (k : Drops t u) : Drops (.app f t) (.app g u) := by
  simp only [Drops,both_sizes,weight] at h k ⊢
  omega

end Matching.Side
