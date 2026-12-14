import SidePure

namespace Matching.Side

open Visibility
open CompleteHead (altered exception)

open Profile (Callback)

def number : Ty → Nat
  | .atom _ => 0
  | a ⇒ b => number b + if a.result = b.result then 1 else 0

def unary : Ty → Bool
  | .atom _ => true
  | a ⇒ b => decide (a.result = b.result → a = Callback b.result a.arity) && unary b

def Shape (a : Ty) := number a ≤ 1 ∧ unary a = true

def Good (a : Ty) := a.order ≤ 3 ∨ Shape a

/-- High variable heads can have at most one argument returning
their own result atom. That argument must be a unary callback. -/
def guardTy (a : Ty) :=
  decide (a.order ≤ 3) || (decide (number a ≤ 1) && unary a)

def check (head : Bool) (a : Ty) : Bool :=
  match a with
  | .atom _ => true
  | a ⇒ b => (!head || guardTy (a ⇒ b)) && check (!head) a && check head b

variable {a b : Ty} {q : Bool}

theorem guard_eq : guardTy a = true ↔ Good a := by
  simp only [guardTy,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,Good,Shape]

theorem check_arr : check q (a ⇒ b) = true ↔
    (q = true → Good (a ⇒ b)) ∧ check (!q) a = true ∧ check q b = true := by
  cases q <;> simp [check,guard_eq,and_assoc]

theorem checked (h : check true a = true) : Good a := by
  cases a with
  | atom => exact .inl (Nat.le_add_right 1 2)
  | arr => exact (check_arr.mp h).1 rfl

theorem unary_arr (h : unary (a ⇒ b) = true) :
    (a.result = b.result → a = Callback b.result a.arity) ∧ unary b = true :=
  ⟨of_decide_eq_true ((Bool.and_eq_true _ _).mp h).1,((Bool.and_eq_true _ _).mp h).2⟩

end Matching.Side
