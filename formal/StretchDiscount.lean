import StretchEdit

namespace Matching.StretchOps

open Callback
open CompleteHead (Cmp Rates charge cmp_le cmp_ap)

variable {Γ : Ctx} {a b : Ty} {R : Plan Γ} {r s : Rates Γ} {B : Labels Γ}
  {n j : Nat} {q : Bool} {u t : Tm Γ a}

theorem finish_le (h : Cmp 0 a (charge r u) (charge s t)) :
    Cmp 0 a (charge r (finish (some j) n q u)) (charge s t) := by
  cases a with
  | arr => exact h
  | atom =>
    rw [finish]; split
    · exact Nat.zero_le _
    · exact h

theorem discount (p : Priced R r s) (t : Tm Γ a) (B : Labels Γ) (j n : Nat) :
    Cmp 0 a (charge r (edit (some j) B R n t)) (charge s t) := by
  induction t generalizing n with
  | var x =>
    rw [edit,choose]
    split
    · cases h : R x with
      | none => exact p.1 x
      | some u => exact cmp_le (p.2 x u h) (Nat.zero_le _)
    · exact p.1 x
  | con => exact CompleteHead.cmp_zero _
  | app _ _ ih iu =>
    exact finish_le (cmp_ap (ih p B n) (iu p B _))
  | lam _ ih =>
    intro x y g
    exact ih (p.more g) (under B _) _

/-- A partially applied marked head pays already at its variable.
The first layer of a rigid application is due only at ground type. -/
def Hit (B : Labels Γ) (R : Plan Γ) (j n : Nat) (t : Tm Γ a) :=
  (j = n ∧ stops B t = true ∧ hard B R t = false) ∨
    (n ≤ j ∧ j < n + cuts B t ∧ (j = n → hard B R t = true → atom a = true))

theorem hit_of_long (l : Long t) (g : n ≤ j) (h : j < n + cuts B t) :
    Hit B R j n t := by
  refine .inr ⟨g,h,?_⟩
  cases l with
  | base => exact fun _ _ => rfl
  | lam => intro _ e; cases e

theorem hit_var {x : Var Γ a} (h : Hit B R j n (.var x)) : j = n ∧ ∃ v, R x = some v := by
  rcases h with ⟨e,y,z⟩ | ⟨e,y,_⟩
  · refine ⟨e,?_⟩
    rw [stops] at y
    rw [hard,y] at z
    change (R x).isNone = false at z
    cases v : R x with
    | none => rw [v] at z; cases z
    | some u => exact ⟨u,rfl⟩
  · rw [cuts] at y; omega

end Matching.StretchOps
