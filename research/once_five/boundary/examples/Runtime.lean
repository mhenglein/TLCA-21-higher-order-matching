import RigidChecks
/-! Runtime checks of the public solver and finite search, separate from
the correctness proofs. A miss at a bounded stage can occur on a yes input. -/
namespace Matching.OnceSix.Rigid.Runtime
open OnceFive (count)
open OnceFive.Tests (O C)
open OnceSix.Rigid.Tests (below under high)
def simple : Problem := ⟨[O],O,.var .vz,.con 3⟩
def belowTest : Problem := ⟨[OnceSix.Tests.T],C,below,under⟩

#guard count (code simple.lhs) == 1 && count (nf simple.lhs) == 1
#guard cap simple == 0 && Ground.limit simple (cap simple) == 40 && solve simple
#guard cap (OnceSix.Tests.problem true) == 10 && cap (high true) == 46

def atSteps (P : Problem) := [6,7,8].map (search P)
def counts (P : Problem) := [6,7,8].map fun j => (gen P.alphabet j [] OnceSix.Tests.T).length

#guard atSteps (OnceFive.Tests.problem true) == [false,true,true]
#guard atSteps (OnceFive.Tests.problem false) == [false,false,false]
#guard atSteps (OnceSix.Tests.problem true) == [false,true,true]
#guard atSteps (OnceSix.Tests.problem false) == [false,false,false]
#guard atSteps belowTest == [false,true,true]
#guard counts belowTest == [10,18,43]
#guard atSteps (high true) == [false,false,false]
#guard atSteps (high false) == [false,false,false]
#guard counts (high true) == [5,11,18]

end Matching.OnceSix.Rigid.Runtime
