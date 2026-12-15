import RelayDecision
import Constructor

/-! The width can grow even for one fixed left side. The guard
also works for reentry and both verdicts on taller observations. -/
namespace Matching.Relay

open Matching.Examples Counting Demand.BoundTarget

theorem growing (n : Nat) :
    guard (Recall.instanceAt n) = true ∧
    n+1 ≤ budget (Recall.instanceAt n) (fun _ => 0) ∧
    answer? (Recall.instanceAt n) = some true := by
  have p : guard (Recall.instanceAt n) = true := rfl
  have h := (auto p).mpr (Recall.unbounded n).1
  exact ⟨p,(Recall.exact_live n _).mp h,by rw [answer?,ite_eq_left p,h]⟩

theorem reentry :
    (∀ k, Demand.guard Demand.Reentry.problem k = false) ∧
    answer? Demand.Reentry.problem = some true := by
  have p : guard Demand.Reentry.problem = true := rfl
  exact ⟨Demand.Reentry.rejected,by rw [answer?,ite_eq_left p,(auto p).mpr Demand.Reentry.outside.1]⟩

def tall : Tm [] D := .lam (.app (.con 1 : Tm _ D) (.app (.con 1 : Tm _ D) (.var .vz)))

def exampleTrial : Trial :=
  ⟨tall,⟨1,by decide⟩,rfl,
    (frame tall).clip (fun _ => some (.app A (.con 1) (.app A (.con 1) (.var 0)))),rfl⟩

def yesCase := exampleTrial.problem
def noCase := Demand.single (Trial.feed Cellular.Constructor.hide) tall

theorem possible : Solvable yesCase :=
  ⟨push (.lam (.lam (.app (.con 1 : Tm _ D) (.app (.con 1 : Tm _ D) (.var .vz))))) empty,
    conv_iff.mpr rfl⟩

theorem impossible_case : ¬ Solvable noCase := by
  rintro ⟨σ,h⟩
  let e : Assignment Cellular.Bits [] := fun x => nomatch x
  have eq := h.semantic Cellular.Constructor.distinguish e
  change eval Cellular.Constructor.distinguish e (sub σ (Trial.feed Cellular.Constructor.hide)) = eval Cellular.Constructor.distinguish e tall at eq
  erw [eval_sub] at eq
  exact Bool.false_ne_true ((congrFun eq false).symm.trans (congrFun eq true))

theorem taller :
    Profile.answer? yesCase = none ∧ Profile.answer? noCase = none ∧
    guard yesCase = true ∧ guard noCase = true ∧
    answer? yesCase = some true ∧ answer? noCase = some false := by
  have a : guard yesCase = true := rfl
  have b : guard noCase = true := rfl
  have y : Profile.guard yesCase = false := rfl
  have n : Profile.guard noCase = false := rfl
  have u : Cellular.shells yesCase = false := rfl
  have v : Cellular.shells noCase = false := rfl
  have p := no_answer yesCase rfl rfl rfl rfl exampleTrial.rejects
  have q := no_answer noCase rfl rfl rfl rfl (exampleTrial.no_budget Cellular.Constructor.hide)
  refine ⟨?_,?_,a,b,?_,?_⟩
  · simp only [Profile.answer?,Cellular.answer?,y,u,Bool.false_eq_true,ite_false,p]
  · simp only [Profile.answer?,Cellular.answer?,n,v,Bool.false_eq_true,ite_false,q]
  · rw [answer?,ite_eq_left a,(auto a).mpr possible]
  · rw [answer?,ite_eq_left b,Bool.eq_false_iff.mpr (fun e => impossible_case ((auto b).mp e))]

end Matching.Relay
