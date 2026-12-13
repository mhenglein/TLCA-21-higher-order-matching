import Minimal
import Examples

namespace Matching.AtomPath
open Examples Interpolation

/-! A binder-free leaf target with both unknowns free on the left. -/
def leaf : Problem := ⟨[B,B ⇒ A],A,.app (.var (.vs .vz)) (.var .vz),.con 1⟩
def leafSub : Candidate leaf :=
  push (.con 0 : Tm [] B) (push (.lam (.con 1) : Tm [] (B ⇒ A)) empty)

theorem leaf_fits : Fits leaf (pack A leafSub) := by
  have s : Solves leaf leafSub := check_iff.mp (by decide)
  refine ⟨⟨leafSub,rfl,?_⟩,(unpack leaf.lhs leafSub).trans s⟩
  intro a i
  change Var [B,B ⇒ A] a at i
  cases i with
  | vz => exact .base (.con _)
  | vs i =>
    cases i with
    | vz => exact .lam (.base (.con _))
    | vs i => cases i

theorem leaf_exact :
    nf leaf.rhs = .con 1 ∧
    (∃ t, Fits leaf t ∧ changes 0 (code t) = 1) ∧
    ∀ t, Fits leaf t → 1 ≤ changes 0 (code t) := by
  refine ⟨rfl,⟨_,leaf_fits,rfl⟩,?_⟩
  rintro t ⟨⟨σ,rfl,_⟩,_⟩
  exact Nat.le_trans (Nat.le_add_right 1 _) (Nat.le_max_right _ _)

end Matching.AtomPath
