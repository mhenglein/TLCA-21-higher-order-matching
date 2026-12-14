import TwinObstruction

namespace Matching.Twin.GroundProbe

open Examples
open Counting (D R)
open Choice (Duo Want)

abbrev desired := pushL (pushR goal)
abbrev other := pushR goal

def Lane (x : Note) := ∃ n, x = pow pushR n goal

variable {x y z : Note}

theorem lane_head (h : Lane (pushR x)) : Lane x := by
  obtain ⟨n,e⟩ := h
  cases n with
  | zero => cases e
  | succ n =>
    have r : pushR x = pushR (pow pushR n goal) := e
    exact ⟨n,by cases x; generalize pow pushR n goal = u at r ⊢; cases u; cases r; rfl⟩

theorem no_left (x : Note) : ¬ Lane (pushL x) := by
  rintro ⟨n,h⟩
  cases n <;> cases h

theorem outside : ¬ Lane lost := by
  rintro ⟨n,h⟩
  cases n <;> cases h

theorem start : Lane other := ⟨1,rfl⟩

theorem length (n : Nat) (x : Note) : (pow pushR n x).1.length = x.1.length + n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

theorem even (n : Nat) : pow pushR n (pow pushR n goal) ≠ other := by
  intro e
  rw [← pow_add] at e
  have l := length (n+n) goal
  rw [e] at l
  change 1 = 0 + (n+n) at l
  omega

/-- A relation maintained by the final program. -/
def Block (_ : Nat) (x y : Note) :=
  ¬ Lane x ∧ (x = desired → y ≠ other)

abbrev Pair := Link (M := Marks) Block

theorem dim_pair (a : Ty) : Pair a (dim a) (dim a) := by
  induction a with
  | atom => exact ⟨outside,fun h => nomatch h⟩
  | arr _ _ _ ih => exact fun _ _ _ => ih

end Matching.Twin.GroundProbe
