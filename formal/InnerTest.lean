import Stalled
import ProbeWidth

/-! A single alternative test removes the entire delay. At width zero
    extra tests never help, so this bound is sharp. -/
namespace Matching.Frontier
open Examples Counting Recall Visibility Live

theorem zero_iff (P : Problem) : Tested P 0 ↔ StretchWidth.Within P 0 := by
  refine ⟨fun h => ?_,fun h => direct (from_stretch h)⟩
  simpa [localBound] using uniform h

namespace Delayed

theorem test_limit (n k : Nat) (p : 0 < n) : Tested (problem n) k ↔ 1 ≤ k := by
  constructor
  · intro h
    cases k with
    | zero => exact Nat.le_trans p (minimum (from_stretch ((zero_iff _).mp h)))
    | succ => exact Nat.succ_pos _
  intro le
  refine ⟨_,success n p,?_⟩
  intro a x
  change Var [Y] a at x
  cases x with
  | vs x => cases x
  | vz =>
    let σ : Sub [Y] [] := push (solution n) empty
    have h : Works (problem n) σ Counting.left := (Recall.success n).same_nf
    refine ⟨.lam (collect_long n 0),one_test h ?_⟩
    change Frontier.check k (focus (instanceAt n) σ (.vz : Var [Y] Y)) closedRoles false none
      (solution n) = true
    refine (Bool.and_eq_true _ _).mpr ⟨decide_eq_true (Memory.one _ (Nat.le_succ _) le),?_⟩
    exact Memory.collect_check n 0 _ _ _ (Memory.first n σ) (Nat.le_succ _) le

end Delayed
end Matching.Frontier
