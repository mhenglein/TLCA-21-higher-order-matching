import ScanLimitProgram
import ScanLimitDiverge
import ScanVisitMachine

namespace Matching.Scan.Limit

open HOM.PCP (Input reduce Solution)
open HOM.Computability (Eval)
open HOM.Computability.Diagonal (selfCards)

/-- The diagonal table is independent of the stage number. It has
no match but passes every finite test from ScanLimitFinite. -/
theorem permanent : ∃ d : HOM.Computability.Code,
    (∀ x, (∃ y, Eval d x y) ↔ ¬ Full (reduce (selfCards x))) ∧
    ¬ Solution (selfCards d.write) ∧ Full (reduce (selfCards d.write)) ∧
    Escapes (selfCards d.write) :=
  diverges test eff_test captures

theorem never_stops : ∃ q : Problem, Fifth q ∧ ¬ Solvable q ∧
    (∀ n, OneWorld.stage q n = none) ∧ ¬ LimitTest.Suffices q ∧
    ∃ e : Assignment (frame q.rhs).Base q.unknowns,
      Rows.Wins q e ∧ Rows.Reads q e ∧ LimitTest.Universal q e ∧
      ∀ σ : Candidate q, @values _ (frame q.rhs) σ ≠ @e := by
  obtain ⟨d,_,_,_,m,n,u,e,_,w,s,h,v⟩ := permanent
  exact ⟨instanceOf (selfCards d.write),fifth _,m,n,u,@e,w,s,h,v⟩

/-- Even among the one-group systems, universal finite validity
does not suffice for simultaneous realization. -/
theorem ordered_failure : ∃ p : Input,
    Visit.Group (Kind (reduce p)).result (Visit.trials (reduce p)) ∧
    Full (reduce p) ∧ ¬ Visit.Realizable (reduce p) ∧ Escapes p := by
  obtain ⟨d,_,_,f,e⟩ := permanent
  exact ⟨_,Visit.one_group _ _,f,fun h => e.1 ((Visit.realization _).mp h),e⟩

end Matching.Scan.Limit
