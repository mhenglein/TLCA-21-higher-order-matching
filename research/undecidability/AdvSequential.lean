import AdvTrim

/-! The usual three tests for parallel conjunction. Work in the
partial Boolean model with strict conditionals and divergence. -/
namespace Matching.Adversary.Sequential

open Trim (o)

abbrev P (_ : Nat) := Option Bool
abbrev V := Val P

def compatible (x y z : Option Bool) : Prop :=
  x = none ∨ y = none ∨ x = y ∧ y = z

def related : (a : Ty) → V a → V a → V a → Prop
  | .atom _, x, y, z => compatible x y z
  | .arr a b, f, g, h => ∀ x y z, related a x y z → related b (f x) (g y) (h z)

def bottom : (a : Ty) → V a
  | .atom _ => none
  | .arr _ b => fun _ => bottom b

def branch (a : Ty) (p : Option Bool) (x y : V a) : V a :=
  match p with
  | none => bottom a
  | some true => x
  | some false => y

theorem first (a : Ty) (y z : V a) : related a (bottom a) y z := by
  induction a with
  | atom => exact Or.inl rfl
  | arr _ _ _ ih => exact fun _ _ _ _ => ih _ _

theorem second (a : Ty) (x z : V a) : related a x (bottom a) z := by
  induction a with
  | atom => exact Or.inr (Or.inl rfl)
  | arr _ _ _ ih => exact fun _ _ _ _ => ih _ _

theorem strict_if (a : Ty) :
    related (o ⇒ a ⇒ a ⇒ a) (branch a) (branch a) (branch a) := by
  intro p q r t x y z v x' y' z' w
  change compatible p q r at t
  rcases t with e|e|⟨e,d⟩
  · subst p; exact first _ _ _
  · subst q; exact second _ _ _
  · subst p; subst q
    cases r with
    | none => exact first _ _ _
    | some b => cases b <;> assumption

theorem bool (b : Bool) : related o (some b) (some b) (some b) :=
  Or.inr (Or.inr ⟨rfl,rfl⟩)

variable {Γ : Ctx} {a : Ty}

theorem fundamental (c : Constants P) (pr : ∀ a i, related a (c a i) (c a i) (c a i))
    (t : Tm Γ a) (e f g : Assignment P Γ)
    (env : ∀ {b} (x : Var Γ b), related b (e x) (f x) (g x)) :
    related a (eval c e t) (eval c f t) (eval c g t) := by
  induction t with
  | var x => exact env x
  | con i => exact pr _ _
  | app _ _ ih h => exact ih e f g env _ _ _ (h e f g env)
  | lam _ ih =>
    intro x y z r
    apply ih (extend x e) (extend y f) (extend z g)
    intro _ j
    cases j with
    | vz => exact r
    | vs j => exact env j

abbrev gate := o ⇒ o ⇒ o

def demands (t : V gate) : Prop :=
  t (some false) none = some false ∧
  t none (some false) = some false ∧
  t (some true) (some true) = some true

theorem impossible {t : V gate} (h : related gate t t t) : ¬ demands t := by
  rintro ⟨l,r,q⟩
  have p : compatible (t (some false) none) (t none (some false))
      (t (some true) (some true)) :=
    h _ _ _ (Or.inr (Or.inl rfl)) _ _ _ (Or.inl rfl)
  simp [compatible,l,r,q] at p

/-- Applies to every choice of primitive constants preserving the
relation, including both Booleans, bottom and strict if at each type. -/
theorem no_program (c : Constants P) (pr : ∀ a i, related a (c a i) (c a i) (c a i))
    (t : Tm [] gate) :
    ¬ demands (eval (Γ := []) c (fun x => nomatch x) t) :=
  impossible (fundamental c pr t _ _ _ (fun x => nomatch x))

end Matching.Adversary.Sequential
