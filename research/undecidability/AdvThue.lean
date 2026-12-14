import AdvSourceReach
import AdvRegular
import AdvBareWitness

/-! One executable map from finite directed string rewriting to one
ordinary higher-order βη matching problem. Words use natural numbers
as letters. The finite alphabet is implicit in the input. -/
namespace Matching.Adversary.Source

open Queue (Machine Runs acceptsQueue)
variable {m n : Nat} {X Y : Type}


def controller (R : Rules) (x y : Word) : Controller := compile (program R x y)

def translate (R : Rules) (x y : Word) : Problem :=
  Arena.Code.instanceOf (controller R x y).machine

theorem queue_iff (R : Rules) (x y : Word) :
    Reaches R x y ↔ acceptsQueue (controller R x y).machine :=
  recognizes_iff (correct _)

theorem reduction (R : Rules) (x y : Word) :
    Reaches R x y ↔ Matching.Solvable (translate R x y) :=
  (queue_iff R x y).trans (Arena.Code.reduction _)

theorem open_reduction (R : Rules) (x y : Word) :
    Reaches R x y ↔ Matching.OpenSolvable (translate R x y) :=
  (queue_iff R x y).trans (Arena.Code.open_reduction _)

theorem pure_input (R : Rules) (x y : Word) :
    Arena.Code.PureInput (translate R x y) :=
  Arena.Code.pure_input _

theorem pure_reduction (R : Rules) (x y : Word) :
    Reaches R x y ↔ Arena.Code.PureSolvable (translate R x y) :=
  (queue_iff R x y).trans (Arena.Code.pure_reduction _)

theorem shape (R : Rules) (x y : Word) :
    ∃ t, (translate R x y).unknowns = [t] ∧ t.order = 8 ∧ (translate R x y).result.order = 7 := by
  obtain ⟨h,k,_,l⟩ := Arena.Code.one_unknown (controller R x y).machine
  exact ⟨_,h,k,l⟩

end Matching.Adversary.Source
