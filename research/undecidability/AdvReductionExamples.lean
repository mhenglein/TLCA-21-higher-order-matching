import AdvReduction
import AdvScope
import AdvQueueExample

/-! The rejecting sink admitted an identity bypass in the restricted
construction. The new equation rejects every substitution. -/
namespace Matching.Adversary.Arena.Code

theorem rejection : ¬ Solvable (instanceOf Queue.reject) :=
  fun h => Queue.no_run _ _ ((reduction Queue.reject).mpr h)

theorem open_rejection : ¬ OpenSolvable (instanceOf Queue.reject) :=
  fun h => rejection ((Matching.open_iff _).mp h)

theorem fifo_success : Solvable (instanceOf Queue.sample) :=
  (reduction _).mp Queue.sample_run

theorem contrast : Solvable (Queue.matching Queue.reject) ∧ ¬ Solvable (instanceOf Queue.reject) :=
  ⟨Queue.mismatch.2,rejection⟩

end Matching.Adversary.Arena.Code
