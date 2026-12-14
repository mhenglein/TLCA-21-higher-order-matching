import VisitWidth

namespace Matching.Visit

open Ground (expense)
open Matching.Callback (blockFee)
open Profile (Callback Relay)

/-- At a high head the whole application has a single argument.
The other heads in this control case have order at most three. -/
inductive Ready (M : Nat) (ρ : Ren Γ Δ) : {a : Ty} → Tm Δ a → Prop
  | low {a : Ty} {t : Tm Δ a} (h : a.order ≤ 3) : Ready M ρ t
  | high {i k} (j : Var Γ (Relay i k)) (le : k ≤ M) : Ready M ρ (.var (ρ j))

def Setup (M : Nat) (ρ : Ren Γ Δ) :=
  ∀ {a} (j : Var Δ a), Ready M ρ (.var j)

def Symbols (A : Sig) := ∀ a j, Allowed A a j → a.order ≤ 3

def Free (M : Nat) (ρ : Ren Γ Δ) (t : Tm Δ a) :=
  ∀ c : Nat, Route M ρ t 0 c

def Cheap (M : Nat) (ρ : Ren Γ Δ) (t : Tm Δ a) :=
  ∀ c : Nat, blockFee a ≤ c → Route M ρ t 0 c

variable {Γ Δ : Ctx} {ρ : Ren Γ Δ} {M i k : Nat} {a b : Ty} {t : Tm Δ a}

theorem Setup.more (h : Setup M ρ) (w : a.order ≤ 2) :
    Setup M (fun j => Var.vs (b := a) (ρ j)) := by
  intro _ x
  cases x with
  | vz => exact .low (Nat.le_succ_of_le w)
  | vs j =>
    have step {b} {y : Tm Δ b} (e : Ready M ρ y) :
        Ready M (fun x => Var.vs (b := a) (ρ x)) (ren shift y) := by
      cases e with
      | low g => exact .low g
      | high j l => exact .high j l
    exact step (h j)

theorem inexpensive (p : a.order ≤ 2) : blockFee a = 0 := by
  induction a with
  | atom => rfl
  | arr a b _ ih =>
    obtain ⟨h,k⟩ := Nat.max_le.mp p
    change blockFee b + Ground.charge a = 0
    rw [ih k]
    cases a with
    | atom => rfl
    | arr a b =>
      cases a <;> simp only [Ty.order] at h <;> omega

theorem callback (i k : Nat) :
    (Callback i k).order ≤ 3 ∧ blockFee (Callback i k) = k := by
  induction k with
  | zero => exact ⟨Nat.le_add_right 1 2,rfl⟩
  | succ k ih =>
    exact ⟨Nat.max_le.mpr ⟨Nat.le_refl _,ih.1⟩,congrArg (·+1) ih.2⟩

end Matching.Visit
