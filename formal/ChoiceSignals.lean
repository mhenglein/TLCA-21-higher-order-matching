import ChoiceFamily
import Spines

/-! Two pure inhabitants of a type with two callbacks.
Both preserve the same successful choices of ground holes.
The test can contain any number of uses, even under binders. -/
namespace Matching.Choice

open Examples
open Counting (D R)

abbrev Duo := R ⇒ R ⇒ A

def leftDuo : Tm Γ Duo :=
  .lam (.lam (.app (.var (.vs .vz))
    (.lam (.app (.var (.vs .vz)) (.lam (.var (.vs .vz)))))))

def rightDuo : Tm Γ Duo :=
  .lam (.lam (.app (.var (.vs .vz))
    (.lam (.app (.var (.vs .vz)) (.lam (.app (.var (.vs (.vs (.vs .vz)))) (.lam (.var .vz))))))))

abbrev Y : Obj Duo := fun k l => k (fun z => l (fun _ => z))
abbrev Z : Obj Duo := fun k l => k (fun _ => l (fun _ => k id))

theorem realized : mean leftDuo = Y ∧ mean rightDuo = Z := ⟨rfl,rfl⟩

def Flow (P Q : Spine → Prop) : (a : Ty) → Obj a → Obj a → Prop
  | .atom _, x, y => P x → Q y
  | .arr a b, f, g => ∀ x y, Flow P Q a x y → Flow P Q b (f x) (g y)

variable {P Q : Spine → Prop} {a : Ty} {Γ : Ctx}

theorem duo : Flow P Q Duo Y Z := by
  intro k k' h l l' r p
  by_cases d : Q (l' (fun _ => k' id))
  · exact h (fun z => l (fun _ => z)) (fun _ => l' (fun _ => k' id)) (fun _ _ _ _ => d) p
  have b : Q (k' id) := by
    refine h (fun z => l (fun _ => z)) id ?_ p
    intro x y e t
    by_cases c : P x
    · exact e c
    · exact False.elim (d (r (fun _ => x) (fun _ => k' id) (fun _ _ _ u => False.elim (c u)) t))
  exact h (fun z => l (fun _ => z)) (fun _ => l' (fun _ => k' id))
    (fun x _ _ t => r (fun _ => x) (fun _ => k' id) (fun _ _ _ _ => b) t) p

theorem dark (s : Spine) (h : ¬P s) (k : ∀ (a : Ty) (f x : Spine),
    ¬P (fun n => .app a (f n) (x n))) (a : Ty) :
    ∀ v, Flow P Q a ((bridge a).up s) v := by
  induction a generalizing s with
  | atom => exact fun _ t => False.elim (h t)
  | arr b c _ ih =>
    intro f u v _
    exact ih _ (k b s ((bridge b).down u)) (f v)

variable {m n : Nat}

def Mark (n m : Nat) (s : Spine) := s n = .var m

theorem through (t : Tm Γ a) (e d : Assignment Tree Γ)
    (h : ∀ {b} (j : Var Γ b), Flow (Mark n m) Q b (e j) (d j)) :
    Flow (Mark n m) Q a (eval rigid e t) (eval rigid d t) := by
  induction t with
  | var j => exact h j
  | con j =>
    exact dark (P := Mark n m) (fun _ => .con j) (fun p => nomatch p)
      (fun _ _ _ p => nomatch p) _ _
  | app f u l r =>
    have t := l e d h
    rw [Flow] at t
    exact t _ _ (r e d h)
  | lam t ih =>
    intro x y z
    apply ih (extend x e) (extend y d)
    intro _ j
    cases j with
    | vz => exact z
    | vs i => exact h i

end Matching.Choice
