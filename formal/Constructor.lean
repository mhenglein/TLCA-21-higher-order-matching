import CellExamples

/-! One unary constructor suffices for opposite outcomes outside
    both the new guard and all preceding tests. -/
namespace Matching.Cellular.Constructor
open Matching.Examples Counting Demand.BoundTarget

def wrap (r : Nat) : Tm [] Counting.D := .lam (.app (.con r : Tm _ Counting.D) (.var .vz))

def trial : Trial :=
  ⟨wrap 1,⟨1,by decide⟩,rfl,
    (frame (wrap 1)).clip (fun _ => some (.app A (.con 1) (.var 0))),rfl⟩

def positive := trial.problem
def hide : Tm [A,T] A := .app (.con 2 : Tm _ Counting.D) (.var .vz)
def negative := Demand.single (Trial.feed hide) (wrap 1)

theorem yes : Solvable positive :=
  ⟨push (.lam (.lam (.app (.con 1 : Tm _ Counting.D) (.var .vz)))) empty,conv_iff.mpr rfl⟩

def distinguish : Constants Bits
  | (.atom 0 ⇒ .atom 0), 1 => fun x => x
  | a, _ => zero a

theorem no : ¬ Solvable negative := by
  rintro ⟨σ,h⟩
  let e : Assignment Bits [] := fun x => nomatch x
  have eq := h.semantic distinguish e
  change eval distinguish e (sub σ (Trial.feed hide)) = eval distinguish e (wrap 1) at eq
  erw [eval_sub] at eq
  exact Bool.false_ne_true ((congrFun eq false).symm.trans (congrFun eq true))

theorem lost : Improves (wrap 1) (wrap 2) ∧ Improves (wrap 2) (wrap 1) ∧
    ¬ Conv (wrap 1) (wrap 2) := by
  have z (r s : Nat) : Improves (wrap r) (wrap s) := fun i _ => le_zero i Counting.D
  exact ⟨z _ _,z _ _,by intro e; cases e.same_nf⟩

theorem missed :
    Solvable positive ∧ ¬ Solvable negative ∧
    shells positive = false ∧ shells negative = false ∧
    answer? positive = none ∧ answer? negative = none := by
  have a : shells positive = false := rfl
  have b : shells negative = false := rfl
  have p := no_answer positive rfl rfl rfl rfl trial.rejects
  have q := no_answer negative rfl rfl rfl rfl (trial.no_budget hide)
  exact ⟨yes,no,a,b,by rw [answer?,a,ite_eq_right Bool.false_ne_true,p],
    by rw [answer?,b,ite_eq_right Bool.false_ne_true,q]⟩

theorem still_open : test positive 3 = none ∧ test negative 3 = none := by
  have p : search positive 3 = false := by decide
  have q := Bool.eq_false_iff.mpr (fun h : search negative 3 = true => no (search_sound h))
  have a : conflict positive = false := rfl
  have b : conflict negative = false := rfl
  simp only [test,p,q,a,b,Bool.false_eq_true,ite_false]
  exact missed.2.2.2.2

end Matching.Cellular.Constructor
