import CallbackCode

/-! One rate for a marked operator dominates the cost of every
alternative program at that operator. Combine rates pointwise. -/
namespace Matching.Callback

open CompleteHead (Rate Rates Related Cmp charge zero cmp_zero cmp_charge cmp_pay)

def total (l : List α) : (a : Ty) → (α → Rate a) → Rate a
  | .atom _, v => peak (l.map fun i => (v i : Nat))
  | _ ⇒ b, v => fun x => total l b (fun i => v i x)

variable {α : Type} {a : Ty} {Γ : Ctx} {m i : Nat} {v w : α → Rate a} {r : Rates Γ}

theorem total_mono (l : List α) (p : ∀ j, Cmp 0 a (v j) (w j)) :
    Cmp 0 a (total l a v) (total l a w) := by
  induction a with
  | atom i =>
    change peak (l.map (fun j => (v j : Nat))) ≤ peak (l.map (fun j => (w j : Nat)))
    induction l with
    | nil => exact Nat.le_refl _
    | cons j l ih =>
      exact Nat.max_le.mpr ⟨Nat.le_trans (p j) (Nat.le_max_left _ _),
        Nat.le_trans ih (Nat.le_max_right _ _)⟩
  | arr a b _ ih =>
    rw [Cmp]
    intro x y u
    exact ih (v := fun j => v j x) (w := fun j => w j y) (fun j => p j x y u)

theorem total_each {l : List α} {j : α} (e : j ∈ l)
    (p : Cmp 0 a (v j) (w j)) : Cmp 0 a (v j) (total l a w) := by
  induction a with
  | atom i => exact Nat.le_trans p (le_peak (List.mem_map.mpr ⟨j,e,rfl⟩))
  | arr a b _ ih =>
    rw [Cmp]
    intro x y u
    exact ih (v := fun k => v k x) (w := fun k => w k y) (p x y u)

def high (r : Rates Γ) (g : Panel Γ i m) : Rate (H i m) :=
  CompleteHead.toll 1 _ (total (List.finRange m) (H i m) (fun j => charge r (program g j)))

theorem high_valid (e : Related r r) (g : Panel Γ i m) :
    Cmp 0 (H i m) (high r g) (high r g) :=
  CompleteHead.cmp_toll (l := 0) (total_mono _ (fun _ => cmp_charge e _)) (Nat.le_refl 1)

theorem high_strict (e : Related r r) (g : Panel Γ i m) (j : Fin m) :
    Cmp 1 (H i m) (charge r (program g j)) (high r g) :=
  cmp_pay (total_each (l := List.finRange m) (v := fun k => charge r (program g k))
    (j := j) (by simp) (cmp_charge e _)) (Nat.le_refl _)

end Matching.Callback
