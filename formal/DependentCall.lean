import RepeatExamples

/-! A long left term outside the extended check. The inner argument
    uses the variable bound on the edge back to the same function. -/
namespace Matching.Demand.Reentry
open Examples Counting

def back : Tm Γ H :=
  .lam (.app (.var .vz) (.lam (.app (.var (.vs .vz)) (.lam (.var (.vs .vz))))))

def result : F.Value H := F.denote (back (Γ := []))

theorem unequal : nilVal ≠ yes := by
  intro h
  have w : none = some (Code.con 0) := congrArg (fun x => see F A x slot) h
  cases w

theorem misses (q : F.Value D) (nz : q ≠ fun _ => nilVal) (d : q yes = yes) :
    see F A (result (just q)) slot = none := by
  change see F A (just q (fun x => just q (fun _ => x))) slot = none
  erw [other]
  · rfl
  intro e
  have n := congrFun e nilVal
  have y := congrFun e yes
  change just q (fun _ => nilVal) = q nilVal at n
  change just q (fun _ => yes) = q yes at y
  rw [other (Ne.symm nz)] at n
  rw [d] at y
  by_cases h : (fun _ => yes) = q
  · rw [← h] at n
    exact unequal n
  · rw [other h] at y
    exact unequal y

theorem bad : ¬ Valid F H result := invalid_if result rfl rfl misses

theorem noBudget (k : Nat) : guard (ask back) k = false :=
  rejected_if back result rfl bad k

theorem remains : Long (ask back).lhs ∧ Solvable (ask back) ∧
    Focus.prepare (ask back) = ask back ∧ Focus.check? (ask back) = none := by
  have shape : Long (ask back).lhs :=
    .base (.app (.var _) (.lam (.base (.app (.var _)
      (.lam (.base (.app (.var _) (.lam (.base (.var _))))))))))
  have old : check? (ask back) = none := by
    have b : sufficientTests (ask back) = false := by
      apply Bool.eq_false_iff.mpr
      intro e
      obtain ⟨k,p⟩ := (maximal _).mp e
      rw [noBudget] at p
      cases p
    have o : AtomPath.sorted (ask back) = false := rfl
    rw [check?,Demand.accepts,o,b]
    rfl
  have e : Focus.prepare (ask back) = ask back := by rfl
  refine ⟨shape,⟨push (.lam (.con 0)) empty,conv_iff.mpr rfl⟩,e,?_⟩
  rw [Focus.check?,old]
  exact (congrArg check? e).trans old

end Matching.Demand.Reentry
