import ChoiceSignals

/-! A gate may inspect both callbacks in addition to the
two-callback parameter. If it acts on the first trial by selecting
an input of ground type, it has the same action on the second. -/
namespace Matching.Choice

open Examples
open Counting (R)

abbrev x : Spine := fun _ => .var 2
abbrev f (u : Spine) : Spine := fun n => .app A (.var 0) (u n)
abbrev g (u : Spine) : Spine := fun n => .app A (.var 1) (u n)
abbrev d : Spine := fun _ => .con 0

abbrev k₁ : Obj R := fun q => f (q x)
abbrev k₂ : Obj R := fun q => q (q x)
abbrev l : Obj R := fun r => g (r d)

abbrev Inputs := [Duo,R,R]
def supply (s : Obj Duo) (t : Obj R) : Assignment Tree Inputs :=
  extend s (extend t (extend l reflectVars))

abbrev first := @supply Y k₁
abbrev second := @supply Z k₂

variable {a b : Ty} {m n : Nat} {Q : Spine → Prop}

theorem gate_flow (w : Tm Inputs a) :
    Flow (Mark n m) Q a (eval rigid first w) (eval rigid second w) := by
  apply through
  intro b j
  cases j with
  | vz => exact duo
  | vs j =>
    cases j with
    | vz => exact fun _ _ _ h => nomatch h
    | vs j =>
      cases j with
      | vz => exact fun _ _ _ h => nomatch h
      | vs j => cases j

inductive Projection : (a : Ty) → Obj a → Prop
  | here (b : Ty) : Projection (.atom b.result ⇒ b) (fun s => constant s b)
  | next (c : Ty) {b : Ty} {v : Obj b} (p : Projection b v) :
      Projection (c ⇒ b) (fun _ => v)

theorem dark_constant (a : Ty) (v : Obj a) :
    Flow (Mark n m) Q a (constant d a) v := by
  induction a with
  | atom => exact fun h => nomatch h
  | arr _ _ _ ih => exact fun _ _ _ => ih _

def SameMark (a : Ty) (s t : Obj a) :=
  ∀ n (u : Spine), Flow (Mark n 0) (fun v => v n = u n) a s t

theorem constant_test {s t : Spine} {w : Obj a} (p : ∀ n, Mark n 0 s)
    (q : ∀ n, Flow (Mark n 0) (fun v => v n = t n) a (constant s a) w) :
    w = constant t a := by
  induction a with
  | atom => exact funext fun n => q n (p n)
  | arr b c _ ih =>
    funext v
    exact ih (fun n => q n _ v (dark_constant _ _))

theorem same_projection {v w : Obj a} (h : Projection a v) (p : SameMark a v w) :
    w = v := by
  induction h with
  | here b =>
    funext t
    exact constant_test (s := fun _ => .var 0) (fun _ => rfl)
      (fun n => p n t _ t (fun _ => rfl))
  | next c _ ih =>
    funext t
    exact ih (fun n u => p n u _ t (dark_constant _ _))

theorem gate (w : Tm Inputs a) (h : Projection a (eval rigid first w)) :
    eval rigid second w = eval rigid first w :=
  same_projection h (fun _ _ => gate_flow _)

end Matching.Choice
