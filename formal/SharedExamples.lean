import Varying
import SharedTest

namespace Matching.Exposure.Varying
open Examples Counting Demand.BoundTarget

def g : Tm [] H := Demand.Reentry.back
def d : Tm [] A := .con 0
def x (b : Bool) : Tm [] D :=
  if b then .lam (Middle.fork (.con 0)
    (Middle.fork (.con 0) (Middle.fork (.var .vz) (.con 0)))) else ident A []

def exampleAt (b : Bool) := if b then bad else good
def direct (b : Bool) := solve (Factor.task (x b) Middle.target)

theorem same_task (b : Bool) :
    Solvable (Shared.task g d (x b) Middle.target) ↔ Solvable (exampleAt b) := by
  let lhs := (Shared.task g d (x b) Middle.target).lhs
  let v := Trial.feed (input (if b then Middle.deep else (.var .vz)))
  have e : Conv lhs v := by cases b <;> exact conv_iff.mpr rfl
  have m : exampleAt b = Focus.problem v Middle.target := by cases b <;> rfl
  rw [m]
  change (∃ σ : Sub [T] [], Conv (sub σ lhs) Middle.target) ↔
    ∃ σ : Sub [T] [], Conv (sub σ v) Middle.target
  exact ⟨fun ⟨σ,h⟩ => ⟨σ,(e.symm.subst σ).trans h⟩,
    fun ⟨σ,h⟩ => ⟨σ,(e.subst σ).trans h⟩⟩

theorem decides (b : Bool) : direct b = true ↔ Solvable (exampleAt b) :=
  (Shared.decision (g := g) rfl d _ _).trans (same_task b)

theorem new_answers :
    try? good 3 = none ∧ try? bad 3 = none ∧ Shared.passes g = true ∧
    direct false = true ∧ direct true = false :=
  ⟨obstruction.2.2.2.2.2.2.1,obstruction.2.2.2.2.2.2.2,rfl,
   (decides false).mpr yes,Bool.eq_false_iff.mpr (fun h => no ((decides true).mp h))⟩

def ignore : Tm [] H := .lam (.con 0)

theorem not_required :
    Shared.passes ignore = false ∧ ¬ Sections.Universal (Shared.twice ignore d) ∧
    Solvable (Shared.task ignore d (x true) (.lam (.con 0))) := by
  have m : Shared.passes ignore = false := rfl
  refine ⟨m,fun h => Bool.false_ne_true (m.symm.trans ((Shared.criterion _ _).mpr h)),?_⟩
  exact ⟨push (spare [] T) empty,conv_iff.mpr rfl⟩

end Matching.Exposure.Varying
