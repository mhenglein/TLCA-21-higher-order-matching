import ScanRows
import Reduction

namespace Matching.Scan

/-- The actual single ground equation over the repository syntax. -/
def instanceOf (p : HOM.PCP.Input) := compile (HOM.PCP.reduce p)

theorem reduction (p : HOM.PCP.Input) : HOM.PCP.Solution p ↔ Solvable (instanceOf p) :=
  (HOM.PCP.reduction_correct p).trans (equivalent _).symm

theorem open_reduction (p : HOM.PCP.Input) : HOM.PCP.Solution p ↔ OpenSolvable (instanceOf p) :=
  (reduction p).trans (open_iff _).symm

theorem from_stated (p : HOM.PCP.Input) :
    (∃ ids : List (Fin p.length), ids ≠ [] ∧
      ids.flatMap (fun i => p[i].upper.bits) = ids.flatMap (fun i => p[i].lower.bits)) ↔
    Solvable (instanceOf p) := reduction p

theorem ground (p : HOM.PCP.Input) :
    (instanceOf p).result = O ∧ ∃ x, (instanceOf p).unknowns = [x] ∧ x.order = 5 :=
  one _

end Matching.Scan
