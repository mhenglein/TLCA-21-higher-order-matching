import Rigid
open Matching Matching.Examples
def one : Problem := ⟨[A],A,.var .vz,.con 3⟩
def other : Problem := ⟨[A],A,.app (.lam (.con 2)) (.var .vz),.con 3⟩
#eval solveLow one
#eval solveLow other
#eval solveThird one
#eval solveThird other
#eval [0,1,2,3].map (search rigidProblem)
#eval [0,1,2,3].map (search twoSorts)
#eval [0,1,2,3].map (search probe)
#eval [0,1,2,3].map (search mismatch)
#eval [0,1,2,3].map (search erased)
#eval nf (sub (push witness empty) probe.lhs)
#eval nf probe.rhs
