import TwinTriple

namespace Matching.Twin.GroundProbe

open Examples
open Counting (D R)
open Choice (Duo Want)

abbrev Columns := [R,R,Duo]

def supply (s : Bool) : Assignment Marks Columns :=
  extend (a := R) (D := Marks) (last pushR)
    (extend (a := R) (D := Marks) (first s pushL goal)
      (extend (a := Duo) (D := Marks) (signal s) dark))

def Stable (a : Ty) (f g : Letter a) := ∀ b, Three b a f g g

theorem column {a : Ty} (j : Var Columns a) : Stable a (supply true j) (supply false j) := by
  intro b
  cases j with
  | vz => exact right_three
  | vs i =>
    cases i with
    | vz => exact left_three
    | vs j =>
      cases j with
      | vz => exact host_three
      | vs i => cases i

def read (s : Bool) (t : Tm Columns a) := eval muted (supply s) t

theorem stable {a : Ty} (t : Tm Columns a) : Stable a (read true t) (read false t) :=
  fun b => transfer t _ _ _ (fun j => column j b)

theorem cancel (x : Note) (h : pushL x = desired) : x = other := by
  rcases x with ⟨w,t⟩
  cases h
  rfl

/-- For the second callback the same function is evaluated twice.
The first read fixes the number of q's on both evaluations. -/
theorem doubled {u v : Unary} (h : Stable D u v) (p : u goal = other) :
    ∃ n, v goal = pow pushR n goal ∧ v (v goal) = pow pushR (n+n) goal := by
  obtain ⟨n,r,k⟩ := h (v goal) goal goal (v goal) (fun _ => ⟨0,rfl,rfl⟩) (p ▸ start)
  exact ⟨_,r,k.trans ((congrArg (pow pushR n) r).trans (pow_add _ _ _ _).symm)⟩

theorem sampled {u v : Unary} (h : Stable D u v) :
    Block 0 (first true pushL goal u) (first false pushL goal v) := by
  refine ⟨no_left _,fun e => ?_⟩
  obtain ⟨n,_,k⟩ := doubled h (cancel _ e)
  exact fun r => even n ((pow_add _ _ _ _).symm.trans (k.symm.trans r))

end Matching.Twin.GroundProbe
