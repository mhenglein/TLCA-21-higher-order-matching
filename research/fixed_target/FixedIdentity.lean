import FixedFactor

/-! One fixed right side. The order-five source theorem is
Takeshi Tsukada's HOM.PCP.reduction_correct. -/
namespace Matching.Fixed

open Scan (GT GV GTm mono O D N)
open TypedSpines (arrows)
variable {a b : GT} {g d : List GT} {Γ Δ : Ctx} {ts : List GT}
open Adversary.Trim (C one)
open Adversary.Powers (numeral)
open GroundConversion (ev emptyEnv)
variable {K : Nat → Type}
open Adversary.Powers (Counts up nil dark observe recognize join join_one)
variable {S : Ty}
open HOM.PCP (Input reduce Solution)

def identity : Tm Γ C := .lam (.var .vz)

theorem identity_one : Conv (identity (Γ := Γ)) one :=
  .lam (.eta (.var .vz))

def equation (m : HOM.Matching) : Problem :=
  ⟨[New (arrows m.parameters)],C,product m.equations,identity⟩

def fixed (p : Input) := equation (reduce p)

theorem one_sub (σ : Sub [S] []) : @push [] [] S (σ .vz) empty = @σ := by
  funext _ i
  cases i with
  | vz => rfl
  | vs j => cases j

theorem solve_product (m : HOM.Matching) (w : Tm [] (New (arrows m.parameters))) :
    Solves (equation m) (push w empty) ↔
      ∀ r ∈ m.equations, Conv (sub (push w empty) (row (HOM.Surface.left r)))
        (numeral r.target.toNat) := by
  rw [← factors]
  exact ⟨fun h => Conv.trans h identity_one,fun h => h.trans identity_one.symm⟩

theorem equation_iff (m : HOM.Matching) : m.Solvable ↔ Solvable (equation m) := by
  constructor
  · rintro ⟨v,h⟩
    exact ⟨push (witness v) empty,(solve_product m _).mpr (fun r k => forward r v (h r k))⟩
  · rintro ⟨σ,h⟩
    have q := (solve_product m (σ .vz)).mp (by
      erw [one_sub (S := New (arrows m.parameters)) σ]
      exact h)
    exact ⟨Scan.recover (close (σ .vz)),fun r k => backward r (σ .vz) (q r k)⟩

theorem reduction (p : Input) : Solution p ↔ Solvable (fixed p) :=
  (HOM.PCP.reduction_correct p).trans (equation_iff _)

theorem open_reduction (p : Input) : Solution p ↔ OpenSolvable (fixed p) :=
  (reduction p).trans (Matching.open_iff _).symm

theorem stated (p : Input) :
    (∃ ids : List (Fin p.length), ids ≠ [] ∧
      ids.flatMap (fun i => p[i].upper.bits) = ids.flatMap (fun i => p[i].lower.bits)) ↔
    Solvable (fixed p) := reduction p

theorem exact_shape (p : Input) :
    (∃ t, (fixed p).unknowns = [t] ∧ t.order = 5) ∧ (fixed p).result = ((O ⇒ O) ⇒ (O ⇒ O)) ∧
      HEq (fixed p).rhs (identity (Γ := [])) :=
  ⟨⟨_,rfl,new_order (reduce p)⟩,rfl,HEq.rfl⟩

end Matching.Fixed
