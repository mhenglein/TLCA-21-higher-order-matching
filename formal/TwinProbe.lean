import TwinRead

namespace Matching.Twin.GroundProbe

open Examples
open Counting (D R)
open Choice (Duo Want)

/-- Any number of ground arguments, at any atoms. -/
def groundArgs : List Nat → Ty → Ty
  | [], a => a
  | i :: is, a => .atom i ⇒ groundArgs is a

def ask (s : Bool) : (is : List Nat) → Letter (groundArgs is D) → Letter (groundArgs is A)
  | [], u => first s pushL goal u
  | _ :: is, f => fun x => ask s is (f x)

theorem safe (is : List Nat) (u v : Letter (groundArgs is D)) (p : Stable (groundArgs is D) u v) :
    Pair (groundArgs is A) (ask true is u) (ask false is v) := by
  induction is with
  | nil => exact sampled p
  | cons i is ih =>
    intro x y h
    have h : Block i x y := h
    exact ih (u x) (v y) (fun b => p b x y y (fun w => False.elim (h.1 w)))

def probe (s : Bool) (is : List Nat) (t : Tm Columns (groundArgs is D)) : Letter (groundArgs is A) :=
  ask s is (read s t)

theorem probe_pair (is : List Nat) (u : Tm Columns (groundArgs is D)) :
    Pair (groundArgs is A) (probe true is u) (probe false is u) :=
  safe is _ _ (stable u)

end Matching.Twin.GroundProbe
