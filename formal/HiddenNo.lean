import BoundTarget

/-! The same functional target, hidden call and unknown type can
    escape the procedure even when there is no solution. -/
namespace Matching.Demand.BoundTarget
open Examples Counting

def constantBody : Tm [T] A :=
  .app (.app (.var .vz) Reentry.back) (.con 0)

def constantLeft : Tm [T] D := .lam (ren shift constantBody)
def negative := single constantLeft target

theorem impossible : ¬ Solvable negative := by
  rintro ⟨σ,h⟩
  let e : Assignment carrier [] := fun j => nomatch j
  have q := Conv.semantic allZero h e
  change eval allZero e (sub σ constantLeft) = eval allZero e (ident A []) at q
  erw [eval_sub] at q
  have h0 := congrFun q false
  have h1 := congrFun q true
  simp only [constantLeft,ident,eval,extend] at h0 h1
  exact Bool.false_ne_true (h0.symm.trans h1)

namespace Trial
variable (w : Trial)

def feed (x : Tm [A,T] A) : Tm [T] D :=
  .lam (.app (.app (.var (.vs .vz)) Reentry.back) x)

theorem read_feed (x : Tm [A,T] A) (v : w.F.Value T) :
    read (single (feed x) w.target) (w.set v) =
    (w.F.view D).down (fun z => v w.root (eval w.F.interp (extend z (w.set v)) x)) 0 := rfl

theorem no_budget (x : Tm [A,T] A) (k : Nat) : guard (single (feed x) w.target) k = false := by
  have good : Success (single (feed x) w.target) (w.set w.select) := by
    erw [Success,w.read_feed,w.accepts_root]
    exact w.hit
  exact w.excludes _ good rfl k

end Trial

theorem no_budget (k : Nat) : guard negative k = false :=
  identityTrial.no_budget (.con 0) k

theorem both : Solvable problem ∧ ¬ Solvable negative ∧
    Focus.answer? problem = none ∧ Focus.answer? negative = none :=
  ⟨unanswered.1,impossible,unanswered.2.2.2.2,no_answer negative rfl rfl rfl rfl no_budget⟩

end Matching.Demand.BoundTarget
