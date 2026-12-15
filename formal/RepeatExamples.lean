import Simplify
import DemandExamples

namespace Matching.Focus
open Examples
open Demand (Valid single_guard call arrow see costs size maximal)
namespace Repeat
abbrev Y := Counting.Y
abbrev J := D A 0
abbrev G := H A 0

def simple : Tm Γ G := .lam (.app (.var .vz) (.lam (.var .vz)))
def request := Demand.single (.app (.var .vz : Tm [Y] Y) simple) Demand.Reentry.target

theorem calculated : prepare Demand.Reentry.problem = request := by rfl

theorem valid_id (F : Frame) : Valid F J (fun x => x) := by
  apply arrow.mpr
  intro x
  refine ⟨rfl,?_⟩
  intro p c h
  refine ⟨[p],fun _ _ => rfl,?_,?_,fun y e => (e p List.mem_cons_self).trans h⟩
  · intro q m; rw [List.mem_singleton.mp m]; exact ⟨c,h⟩
  · simp only [costs,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,h,size]
    exact Nat.le_refl _

theorem valid (F : Frame) :
    Valid F (Y ⇒ A) (F.denote (.lam (.app (.var .vz : Tm [Y] Y) simple))) :=
  call (F := F) (a := G) (i := 0) _ (call (F := F) (a := J) (i := 0) _ (valid_id F))

theorem safe : Demand.accepts request = true := by
  apply (Bool.or_eq_true _ _).mpr
  right
  apply (maximal _).mpr
  exact ⟨_,single_guard _ _ (valid _)⟩

theorem newly_solved :
    Demand.check? Demand.Reentry.problem = none ∧ check? Demand.Reentry.problem = some true := by
  have y : Solvable request := calculated ▸ (run_iff _ _).mpr Demand.omitted.1
  have z := (Demand.solve_iff safe).mpr y
  refine ⟨Demand.omitted.2,?_⟩
  rw [check?,Demand.omitted.2]
  change Demand.check? (prepare Demand.Reentry.problem) = _
  rw [calculated,Demand.check?,ite_eq_left safe,z]

def twice : Tm [] A := .app (.con 1 : Tm [] J) (.app (.con 1 : Tm [] J) (.con 0))
def test : Tm [] (G ⇒ A) :=
  .lam (.app (.var .vz) (.lam (.app (.con 1 : Tm _ J) (.app (.var .vz) (.con 0)))))

def before := problem (.app test Demand.Reentry.again) twice
def after := problem (.app test simple) twice

theorem caution : ¬ Safe 0 A (nf twice) ∧ pass 0 before = before ∧
    (simplify 0 before.lhs).out = after.lhs ∧ Solvable before ∧ ¬ Solvable after := by
  refine ⟨(by intro h; cases h),rfl,rfl,⟨empty,conv_iff.mpr rfl⟩,?_⟩
  rintro ⟨σ,p⟩
  have q := Conv.same_nf p
  change nf (sub σ (.app test simple)) = nf twice at q
  rw [empty_unique σ empty] at q
  cases q

end Repeat
end Matching.Focus
