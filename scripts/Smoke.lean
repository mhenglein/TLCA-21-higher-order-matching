import Whole
import Two
import Cycle
open Matching Matching.Examples
def one : Problem := ⟨[A],A,.var .vz,.con 3⟩
def other : Problem := ⟨[A],A,.app (.lam (.con 2)) (.var .vz),.con 3⟩
#eval solveLow one
#eval solveLow other
#eval solveThird one
#eval solveThird other
#eval solveFourth one
#eval solveFourth other
#eval [0,1,2].map (search loopProblem)
#eval [0,1,2,3].map (search rigidProblem)
#eval [0,1,2,3].map (search twoSorts)
#eval [0,1,2,3].map (search probe)
#eval [0,1,2,3].map (search mismatch)
#eval [0,1,2,3].map (search erased)
#eval nf (sub (push witness empty) probe.lhs)
#eval nf probe.rhs
#eval Counting.ids (Counting.packed 4)
#eval check (.app (Counting.packed 2) (Interpolation.close Counting.left)) (Counting.right 2)
#eval Live.solve one 0
#eval Live.solve other 0
#eval Reuse.trips (Counting.chain 4 0)
#eval [0,1,2].map (fun w => Live.narrow w (Counting.answer 4))

#eval AtomPath.solveSorted one
#eval AtomPath.solveSorted other
#eval [loopProblem, AtomPath.cyclic, fifthProblem].map AtomPath.sorted
#eval AtomPath.fuel AtomPath.cyclic
