import AllTests
import Reentry

namespace Matching.Demand
open Examples Counting Visibility

theorem shared (t : Tm [] A) :
    AtomPath.sorted (single left t) = false ∧ sufficientTests (single left t) = true ∧
    (solve (single left t) = true ↔ Solvable (single left t)) := by
  have h := (maximal _).mpr ⟨_,shared_left t⟩
  have e : AtomPath.sorted (single left t) = false := by rfl
  exact ⟨e,h,solve_iff ((Bool.or_eq_true _ _).mpr (Or.inr h))⟩

theorem strict (n : Nat) (t : Tm [] A) :
    AtomPath.sorted (Dispatch.task n t) = false ∧ accepts (Dispatch.task n t) = true := by
  have y : sufficientTests (Dispatch.task n t) = true :=
    (maximal _).mpr ⟨_,Dispatch.covers_all _ t⟩
  exact ⟨(Dispatch.higher n t).2.1,(Bool.or_eq_true _ _).mpr (Or.inr y)⟩

theorem both (n : Nat) :
    check? (Dispatch.task n (Dispatch.yes n)) = some true ∧
    check? (Dispatch.task n Dispatch.no) = some false := by
  have p := (strict n (Dispatch.yes n)).2
  have q := (strict n Dispatch.no).2
  have y := (solve_iff p).mpr (Dispatch.hit n)
  have z := Bool.eq_false_iff.mpr (fun h => Dispatch.miss n ((solve_iff q).mp h))
  rw [check?,check?,ite_eq_left p,ite_eq_left q,y,z]
  exact ⟨rfl,rfl⟩

theorem omitted : Solvable Reentry.problem ∧ check? Reentry.problem = none := by
  have z : sufficientTests Reentry.problem = false := by
    apply Bool.eq_false_iff.mpr
    intro e
    obtain ⟨k,h⟩ := (maximal _).mp e
    rw [Reentry.rejected] at h
    cases h
  exact ⟨Reentry.outside.1,by rw [check?,accepts,Reentry.outside.2.1,z]; rfl⟩

end Matching.Demand
