import LoftSuite
import SidePair

namespace Matching.Loft

open Matching.Examples Counting

theorem growing (n : Nat) : guard (Recall.instanceAt n) = true ∧
    n+1 ≤ budget (Recall.instanceAt n) ∧ answer? (Recall.instanceAt n) = some true := by
  have h : guard (Recall.instanceAt n) = true := by
    refine (Bool.and_eq_true _ _).mpr ⟨rfl,List.all_eq_true.mpr ?_⟩
    intro x m
    have k := (Recall.fixed n _).mp m
    simp only [Recall.vocabulary,List.mem_cons,List.not_mem_nil,or_false] at k
    rcases k with (k|k|k|k|k|k) <;> cases k <;> rfl
  exact ⟨h,(Recall.exact_live n _).mp ((auto h).mpr
    (Recall.unbounded n).1),retains (Side.growing n).2.2⟩

theorem reentry : guard Demand.Reentry.problem = true ∧
    answer? Demand.Reentry.problem = some true := ⟨rfl,retains Side.reentry.2⟩

theorem excluded :
    Rank.check false (StirlingBound.X StirlingBound.Z) = false ∧
    Rank.check false (StirlingBound.X StirlingBound.U) = false ∧
    guard StretchOps.yes = false ∧ guard Side.yes = false :=
  ⟨rfl,rfl,rfl,rfl⟩

end Matching.Loft
