import Middle

namespace Matching.Project
open Cellular.Constructor

theorem gained :
    Cellular.test positive 3 = none ∧ Cellular.test negative 3 = none ∧
    accepts positive = true ∧ accepts negative = true ∧
    answer? positive 3 = some true ∧ answer? negative 3 = some false :=
  ⟨still_open.1,still_open.2,rfl,rfl,keeps (by decide),keeps rfl⟩

end Matching.Project

namespace Matching.Middle

open Examples Counting Demand.BoundTarget Relabel

def trial : Trial :=
  ⟨target,⟨1,by decide⟩,rfl,(frame target).clip
    (fun _ => some (binary 3 (.con 0) (binary 3 (.var 0) (.con 0)))),rfl⟩

def positive := trial.problem

def deep : Tm [A,T] A :=
  fork (.con 0) (fork (.con 0) (fork (.var .vz) (.con 0)))

def negative := Demand.single (Trial.feed deep) target

theorem yes : Solvable positive :=
  ⟨push (.lam (ren shift target)) empty,conv_iff.mpr rfl⟩

def naturals (_ : Nat) := Nat

def count : (a : Ty) → Val naturals a
  | .atom _ => (0 : Nat)
  | .arr _ b => fun _ => count b

def drop : Constants naturals
  | (.atom 0 ⇒ .atom 0 ⇒ .atom 0), 3 => fun (x y : Nat) => if x = 0 then y-1 else x
  | a, _ => count a

theorem no : ¬ Solvable negative := by
  rintro ⟨σ,h⟩
  let e : Assignment naturals [] := fun x => nomatch x
  have eq := h.semantic drop e
  change eval drop e (sub σ (Trial.feed deep)) = eval drop e target at eq
  erw [eval_sub] at eq
  have bad : 0 = 1 := (congrFun eq (0 : Nat)).symm.trans (congrFun eq (2 : Nat))
  cases bad

/-- No replacement of rigid constants can reduce this negative
    instance to a negative one with a terminal target. -/
theorem erased (F : Image) (p : Cellular.terminal (nf (map F target)) = true) :
    Solvable (act F negative) := by
  obtain ⟨n,q⟩ := flat F p
  refine ⟨push (.lam (.lam (.con n)) : Tm [] T) empty,?_⟩
  exact (conv_iff.mpr (show nf (sub (push (.lam (.lam (.con n)) : Tm [] T) empty)
    (map F (Trial.feed deep))) = nf (.lam (.con n) : Tm [] Counting.D) from rfl)).trans q.symm

theorem old :
    Cellular.answer? positive = none ∧ Cellular.answer? negative = none := by
  have p := no_answer positive rfl rfl rfl rfl trial.rejects
  have q := no_answer negative rfl rfl rfl rfl (trial.no_budget deep)
  have a : Cellular.shells positive = false := rfl
  have b : Cellular.shells negative = false := rfl
  exact ⟨by rw [Cellular.answer?,a,ite_eq_right Bool.false_ne_true,p],
    by rw [Cellular.answer?,b,ite_eq_right Bool.false_ne_true,q]⟩

theorem missed :
    Solvable positive ∧ ¬ Solvable negative ∧
    Project.accepts positive = false ∧ Project.accepts negative = false ∧
    Project.answer? positive 3 = none ∧ Project.answer? negative 3 = none := by
  have p : search positive 3 = false := by decide
  have q := Bool.eq_false_iff.mpr (fun h : search negative 3 = true => no (search_sound h))
  have a : Cellular.conflict positive = false := rfl
  have b : Cellular.conflict negative = false := rfl
  have u : Project.try? positive 3 = none := by decide
  have v : Project.try? negative 3 = none := by decide
  refine ⟨yes,no,rfl,rfl,?_⟩
  simp only [Project.answer?,u,v,Cellular.test,p,q,a,b,Bool.false_eq_true,ite_false]
  exact old

end Matching.Middle
