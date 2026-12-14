import VisitBasic
import RelayExamples
import TwinGroup

namespace Matching.Visit

open Matching.Examples Counting

variable {P : Problem}

theorem single (e : P.unknowns = [Y]) (h : Symbols P.alphabet) : Applies P 0 := by
  intro a m
  rw [e,List.mem_singleton] at m
  subst a
  have c : Y ∈ P.palette :=
    List.mem_flatMap.mpr ⟨Y,List.mem_append_left _ (by rw [e]; exact List.mem_cons_self),
      Y.mem_pieces⟩
  have r : 1 ≤ StretchOps.maximum P := (StretchOps.extras c).1.split.1.split.1.self.1
  apply zero h
  intro _ j
  change Var [Counting.H] _ at j
  cases j with
  | vz => exact .high (i := 0) (k := 1) .vz r
  | vs x => cases x

theorem growing (n : Nat) : Applies (Recall.instanceAt n) 0 ∧
    n+1 ≤ budget (Recall.instanceAt n) 0 ∧ solve (Recall.instanceAt n) 0 = true := by
  have h : Applies (Recall.instanceAt n) 0 := by
    apply single rfl
    intro a j q
    rcases q with m|⟨_,rfl,_⟩
    · have k := (Recall.fixed n _).mp m
      simp only [Recall.vocabulary,List.mem_cons,List.not_mem_nil,or_false] at k
      rcases k with (k|k|k|k|k|k) <;> cases k <;> decide
    · exact Nat.le_add_right 1 2
  have w := (solve_iff h).mpr (Recall.unbounded n).1
  exact ⟨h,(Recall.exact_live n _).mp w,w⟩

theorem reentry : (∀ k, Demand.guard Demand.Reentry.problem k = false) ∧
    Applies Demand.Reentry.problem 0 ∧ solve Demand.Reentry.problem 0 = true := by
  have h : Applies Demand.Reentry.problem 0 := by
    apply single rfl
    intro a j q
    rcases q with m|⟨_,rfl,_⟩
    · change (a,j) ∈ [(A,0)] at m
      rw [List.mem_singleton] at m
      cases m
      decide
    · exact Nat.le_add_right 1 2
  exact ⟨Demand.Reentry.rejected,h,(solve_iff h).mpr Demand.Reentry.outside.1⟩

end Matching.Visit
