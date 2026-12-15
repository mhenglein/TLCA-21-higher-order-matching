import Prefixes
import ProjectExamples

namespace Matching.Exposure

open Examples Counting Demand.BoundTarget

theorem recovered :
    Project.answer? Middle.positive 3 = none ∧ Project.answer? Middle.negative 3 = none ∧
    eligible Middle.positive = true ∧ eligible Middle.negative = true ∧
    try? Middle.positive 3 = some true ∧ try? Middle.negative 3 = some false := by
  have a : eligible Middle.positive = true := by decide
  have b : eligible Middle.negative = true := by decide
  have y := (complete a).mpr Middle.yes
  have n := Bool.eq_false_iff.mpr (fun e => Middle.no ((complete b).mp e))
  exact ⟨Middle.missed.2.2.2.2.1,Middle.missed.2.2.2.2.2,a,b,
    by rw [try?,ite_eq_left a,y],by rw [try?,ite_eq_left b,n]⟩

/-- Removing the leading lambda leaves height three. -/
theorem sizes :
    hidden Middle.positive = true ∧ hidden Middle.negative = true ∧
    (prepare Middle.positive).unknowns = [D] ∧ (prepare Middle.negative).unknowns = [D] ∧
    body Middle.target = 3 ∧ (menu Middle.target D).length = 38 := by decide

/-- X receives one ground argument. The identity choice exposes Y
    at a bound function h. The constant choice erases Y altogether. -/
def nested (z : Bool) : Problem where
  unknowns := [D,Y]
  result := A ⇒ H ⇒ A
  lhs := .lam (.lam (.app (.var (.vs (.vs .vz)))
                      (.app (.var (.vs (.vs (.vs .vz)))) (.var .vz))))
  rhs := .lam (.lam (.app (.var .vz) (.lam (.app (.var .vz)
                     (if z then .var (.vs (.vs .vz)) else .con 0)))))

def profile (p : Problem) :=
  (stage p).map fun q => (hidden q,independent q,(stage q).length)

theorem two_rounds (z : Bool) :
    Y.order = 5 ∧ ready (nested z) = false ∧
    profile (nested z) = [(true,true,1),(false,false,3)] ∧
    (residuals (nested z)).length = 4 ∧ accepts (nested z) = true ∧
    solve (nested z) = !z := by
  cases z <;> decide

theorem nested_iff (z : Bool) : Solvable (nested z) ↔ z = false := by
  obtain ⟨_,_,_,_,h,p⟩ := two_rounds z
  rw [← decision h,p,Bool.not_eq_true']

end Matching.Exposure
