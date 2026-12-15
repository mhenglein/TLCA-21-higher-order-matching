import ExposureExamples

/-! Two different first arguments. In the second call the function
    supplied to U closes over a term in the scope of z. -/
namespace Matching.Exposure.Varying
open Examples Counting Demand.BoundTarget Middle

def input (x : Tm [A,T] A) : Tm [A,T] A :=
  .app (.app (.var (.vs .vz)) (.lam (ren shift x))) (.con 0)

def prompt (x : Tm [A,T] A) := Demand.single (Trial.feed (input x)) Middle.target

def good := prompt (.var .vz)
def bad := prompt deep

/-- The outer g sees a constant function. The inner argument
    returns z no matter which function it receives. -/
def witness : Tm [] T :=
  .lam (.lam (.app (.var (.vs .vz))
    (.lam (fork (.con 0) (fork (.var (.vs .vz)) (.con 0))))))

theorem yes : Solvable good := ⟨push witness empty,conv_iff.mpr rfl⟩

theorem no : ¬ Solvable bad := by
  rintro ⟨σ,h⟩
  let e : Assignment naturals [] := fun x => nomatch x
  have eq := h.semantic drop e
  change eval drop e (sub σ (Trial.feed (input deep))) = eval drop e Middle.target at eq
  erw [eval_sub] at eq
  have clash : 0 = 1 := (congrFun eq (0 : Nat)).symm.trans (congrFun eq (2 : Nat))
  cases clash

theorem missed (p : Problem) (x : Tm [A,T] A) (e : p = prompt x)
    (f : Focus.prepare p = p) (r : Focus.residual p = p)
    (u : Project.try? p 3 = none) (c : Cellular.conflict p = false)
    (k : search p 3 = false) (a : Cellular.shells p = false)
    (y : eligible p = false) (z : ready p = false) (w : accepts p = false) :
    try? p 3 = none := by
  subst p
  have g := no_answer _ f r rfl rfl (trial.no_budget (input x))
  simp only [try?,y,answer?,z,w,Project.answer?,u,Cellular.test,c,k,
    Cellular.answer?,a,g,Bool.false_or,Bool.false_eq_true,ite_false]

theorem obstruction :
    Solvable good ∧ ¬ Solvable bad ∧ step good = none ∧ step bad = none ∧
    hidden good = true ∧ hidden bad = true ∧ try? good 3 = none ∧ try? bad 3 = none := by
  refine ⟨yes,no,rfl,rfl,rfl,rfl,?_,?_⟩
  · exact missed good _ rfl rfl rfl (by decide) rfl (by decide) rfl rfl rfl rfl
  · exact missed bad _ rfl rfl rfl (by decide) rfl (by decide) rfl rfl rfl rfl

end Matching.Exposure.Varying
