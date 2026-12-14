import TwinWord

namespace Matching.Twin

open Examples
open Counting (R)
open Choice (Duo Want)

variable {M : Nat → Type} {C : Constants M} {Γ : Ctx} {a : Ty}
  {S : ∀ i, Note → M i → Prop}

def Link (S : ∀ i, Note → M i → Prop) : (a : Ty) → Letter a → Val M a → Prop
  | .atom i, x, y => S i x y
  | a ⇒ b, f, g => ∀ x y, Link S a x y → Link S b (f x) (g y)

theorem relate (t : Tm Γ a) (h : ∀ a j, Link S a (dim a) (C a j))
    (e : Assignment Marks Γ) (d : Assignment M Γ)
    (p : ∀ {a} (x : Var Γ a), Link S a (e x) (d x)) :
    Link S a (eval muted e t) (eval C d t) := by
  induction t with
  | var x => exact p x
  | con j => exact h _ j
  | app _ _ l r => exact (l e d p) _ _ (r e d p)
  | lam _ ih =>
    intro x y q
    apply ih (extend x e) (extend y d)
    intro _ j
    cases j with
    | vz => exact q
    | vs j => exact p j

def Reads (p q : Note → Note) (x : Note) (_ : Nat) (u v : Note) := render p q x u = v

theorem preserves (p q : Note → Note) (x : Note) (a : Ty) :
    Link (M := Marks) (Reads p q x) a (dim a) (dim a) := by
  induction a with
  | atom => rfl
  | arr _ _ _ ih => exact fun _ _ _ => ih

theorem expands (t : Tm [] Want) (b : Bool) (p q : Note → Note) (x : Note) :
    eval muted dark t (signal b) (first b p x) (last q) = render p q x (report t b) := by
  have h := relate (C := muted) (S := Reads p q x) t (fun a _ => preserves p q x a)
    dark dark (fun j => nomatch j)
  have r : Link (M := Marks) (Reads p q x) Duo (signal b) (signal b) := by
    intro k m u l n v
    cases b
    · exact u _ _ (fun _ _ _ => v _ _ (fun _ _ _ => u _ _ (fun _ _ h => h)))
    · exact u _ _ (fun _ _ h => v _ _ (fun _ _ _ => h))
  have a : Link (M := Marks) (Reads p q x) R (first b pushL goal) (first b p x) := by
    intro k m f
    cases b
    · exact f _ _ (f _ _ rfl)
    · exact congrArg p (f _ _ rfl)
  have z : Link (M := Marks) (Reads p q x) R (last pushR) (last q) :=
    fun _ _ f => congrArg q (f _ _ rfl)
  exact Eq.symm (h _ _ r _ _ a _ _ z)

end Matching.Twin
