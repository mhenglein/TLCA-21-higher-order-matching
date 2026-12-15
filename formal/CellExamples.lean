import Shortcuts
import HiddenNo
import Family

namespace Matching.Cellular.Examples
open Matching.Examples Counting Demand.BoundTarget

theorem pair :
    Focus.answer? problem = none ∧ Focus.answer? negative = none ∧
    shells problem = true ∧ shells negative = true ∧
    answer? problem = some true ∧ answer? negative = some false := by
  have a : shells problem = true := rfl
  have b : shells negative = true := rfl
  have yes := (solve_iff a).mpr both.1
  have no := Bool.eq_false_iff.mpr (fun h => Demand.BoundTarget.impossible ((solve_iff b).mp h))
  exact ⟨both.2.2.1,both.2.2.2,a,b,by rw [answer?,ite_eq_left a,yes],by rw [answer?,ite_eq_left b,no]⟩

theorem quick : test problem 3 = some true ∧ test negative 3 = some false :=
  ⟨covered pair.2.2.2.2.1,covered pair.2.2.2.2.2⟩

/-- One functional argument and two ground requests, using a single
    fifth-order unknown on both branches under a bound constructor. -/
abbrev Join := A ⇒ A ⇒ B
def inside (z : Tm [Join,A,T] A) : Tm [Join,A,T] A :=
  .app (.app (.var (.vs (.vs .vz))) Demand.Reentry.back) z

def left : Tm [T] (A ⇒ Join ⇒ B) :=
  .lam (.lam (.app (.app (.var .vz) (inside (.var (.vs .vz)))) (inside (.con 6))))

def goal (n : Nat) : Tm [] (A ⇒ Join ⇒ B) :=
  .lam (.lam (.app (.app (.var .vz) (.var (.vs .vz))) (.con n)))

def shared (n : Nat) := Focus.problem left (goal n)

theorem useful (n : Nat) : T.order = 5 ∧ terminal (nf (goal n)) = false ∧
    shells (shared n) = true ∧ widthLimit (shared n) = 5 ∧
    (solve (shared n) = true ↔ Solvable (shared n)) :=
  ⟨rfl,rfl,rfl,rfl,solve_iff rfl⟩

theorem projected : Solves (shared 6) (push (.lam (ident A _)) empty) :=
  conv_iff.mpr rfl

theorem exactly (n : Nat) : Solvable (shared n) ↔ n = 6 := by
  refine ⟨?_,fun h => h.symm ▸ (show Solvable (shared 6) from ⟨_,projected⟩)⟩
  rintro ⟨σ,h⟩
  have q := h.semantic rigid reflectVars
  change eval rigid reflectVars (sub σ left) = eval rigid reflectVars (goal n) at q
  erw [eval_sub] at q
  let r : Obj A := fun _ => .con 6
  let j : Obj Join := fun x y m => .app A (x m) (y m)
  have e := congrFun (congrFun (congrFun q r) j) 0
  let x := eval rigid reflectVars (σ .vz) (eval rigid reflectVars (Demand.Reentry.back (Γ := []))) r 0
  change Code.app A x x = Code.app A (.con 6) (.con n) at e
  obtain ⟨_,p,q⟩ := Code.app.inj e
  exact Code.con.inj (q.symm.trans p)

/-- The width bound cannot hold without some condition on the problem. -/
theorem fails (n : Nat) (p : 4 ≤ n) :
    Solvable (Recall.instanceAt n) ∧ solve (Recall.instanceAt n) = false ∧
      shells (Recall.instanceAt n) = false := by
  have k := (Recall.family n).2.2.2.2
  obtain ⟨σ,h,_⟩ := (k (n+1)).mpr (Nat.le_refl _)
  have y : Solvable (Recall.instanceAt n) := ⟨σ,h⟩
  have d : widthLimit (Recall.instanceAt n) = 4 := rfl
  have w : solve (Recall.instanceAt n) = false := by
    apply Bool.eq_false_iff.mpr
    rw [ne_eq,solve,Live.exact_width,k,d]
    omega
  exact ⟨y,w,Bool.eq_false_iff.mpr fun m =>
    Bool.false_ne_true (w.symm.trans ((solve_iff m).mpr y))⟩

end Matching.Cellular.Examples
