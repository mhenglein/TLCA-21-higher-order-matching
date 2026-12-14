import ChoiceGates

/-! A caller with two binary callbacks. Each callback takes two
unary endomorphisms. Words record uses of these endomorphisms, and
a bit distinguishes a supplied argument from a lost result. -/
namespace Matching.Twin

open Examples
open Counting (D R)
open Choice (Duo Want)

abbrev Word := List Bool
abbrev Note := Word × Bool
abbrev Marks (_ : Nat) := Note
abbrev Letter := Val Marks

def dim : (a : Ty) → Letter a
  | .atom _ => ([],false)
  | _ ⇒ b => fun _ => dim b

def muted : Constants Marks := fun a _ => dim a
def dark : Assignment Marks [] := fun x => nomatch x

abbrev pushL (v : Note) : Note := (true :: v.1,v.2)
abbrev pushR (v : Note) : Note := (false :: v.1,v.2)
abbrev goal : Note := ([],true)
abbrev lost : Note := ([],false)

abbrev signal (b : Bool) : Letter Duo :=
  if b then (fun k l => k (fun z => l (fun _ => z)))
  else (fun k l => k (fun _ => l (fun _ => k id)))

abbrev first (b : Bool) (p : Note → Note) (x : Note) : Letter R :=
  if b then fun k => p (k x) else fun k => k (k x)

abbrev last (q : Note → Note) : Letter R := fun r => q (r lost)

def report (t : Tm [] Want) (b : Bool) : Note :=
  eval muted dark t (signal b) (first b pushL goal) (last pushR)

def applyW (p q : α → α) (x : α) (w : Word) : α :=
  w.foldr (fun j => if j then p else q) x

def render (p q : Note → Note) (x : Note) (v : Note) : Note :=
  applyW p q (if v.2 then x else lost) v.1

theorem left (p q : Note → Note) (x v : Note) :
    render p q x (pushL v) = p (render p q x v) := rfl

theorem right (p q : Note → Note) (x v : Note) :
    render p q x (pushR v) = q (render p q x v) := rfl

end Matching.Twin
