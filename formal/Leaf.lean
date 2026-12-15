import Residual
import DependentCall

/-! Arbitrarily many unknowns of arbitrary order are allowed.
    Only the target and result atoms enter these sufficient conditions. -/
namespace Matching.Focus
variable {Γ : Ctx} {a b : Ty} {i j : Nat} {P : Problem}

theorem absent (t : Tm [] b) (r : b.result ≠ i) (h : clearBelow i (nf t) = true) :
    can i t = true := by
  apply (selection _ _).mpr
  refine ⟨.con 0,?_⟩
  have walk (c : Code) (d : Nat) (m : clearBelow i c = true) :
      matchesAt i (atDepth (.con 0 : Tm [] (.atom i))) none d c = true := by
    induction c generalizing d with
    | var | con => rfl
    | lam _ ih => exact ih (d+1) m
    | app _ _ _ l k =>
      simp only [clearBelow,Bool.and_eq_true,decide_eq_true_eq] at m
      simp only [matchesAt,mark,ite_eq_right m.1,l d m.2.1,k d m.2.2,Bool.and_self]
  rw [usable,mark,ite_eq_right r,walk _ _ h]
  rfl

theorem available (t : Tm [] (.atom i)) (h : clearBelow i (nf t) = true) :
    can i t = true := by
  apply (selection _ _).mpr
  refine ⟨t,?_⟩
  rw [usable,mark,Ty.result,Ty.arity,ite_eq_left rfl,matchesAt]
  have e : atDepth t 0 = nf t := rfl
  rw [e,h,decide_eq_true rfl]
  rfl

theorem leaf (Γ : Ctx) (j r : Nat) (v : Tm Γ (.atom j)) :
    finished (problem v (.con r)) = true := by
  rw [finished,List.all_eq_true]
  intro a _
  change can a.result (.con r : Tm [] (.atom j)) = true
  by_cases m : j = a.result
  · subst j; exact available _ rfl
  · exact absent _ m rfl

theorem ground_rule (v : Tm Γ (.atom i)) (t : Tm [] (.atom i))
    (h : clearBelow i (nf t) = true) (s : ∀ a ∈ Γ, a.result = i) :
    finished (problem v t) = true := by
  rw [finished,List.all_eq_true]
  intro a m
  rw [s a m]
  exact available _ h

theorem leaf_decision (Γ : Ctx) (j r : Nat) (v : Tm Γ (.atom j)) :
    solveRest (problem v (.con r)) = true ↔ Solvable (problem v (.con r)) := by
  apply decision
  rw [AtomPath.sorted,(finished_iff _).mp (leaf Γ j r v)]
  rfl

theorem gained : check? (Demand.Reentry.ask Demand.Reentry.back) = none ∧
    answer? (Demand.Reentry.ask Demand.Reentry.back) = some true := by
  exact ⟨Demand.Reentry.remains.2.2.2,rfl⟩

end Matching.Focus
