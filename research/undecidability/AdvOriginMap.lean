import AdvPackBare

/-! A renaming changes only marks at the answer atom. It leaves
    every value at a data type over atom zero unchanged. -/
namespace Matching.Adversary.Origin

open Trim Arena
open Powers (Model Counts dark black nil)
variable {a b T D : Ty} {Γ Δ : Ctx} {n m j : Nat} {p : Model D → Bool}
abbrev Tag := Option Nat

def Map (φ : Tag → Tag) : (a : Ty) → Model a → Model a → Prop
  | .atom i, x, y => if i = 1 then φ x = y else x = y
  | .arr a b, f, g => ∀ x y, Map φ a x y → Map φ b (f x) (g y)

variable {φ : Tag → Tag}

theorem black_map (h : φ none = none) (a : Ty) : Map φ a (black a) (black a) := by
  induction a with
  | atom i =>
    by_cases e : i = 1
    · subst i
      exact h
    · simp [Map,e]
  | arr _ _ _ ih => exact fun _ _ _ => ih

theorem map_term (h : φ none = none) (t : Tm Γ a) (e g : Assignment Counts Γ)
    (s : ∀ {b} (i : Var Γ b), Map φ b (e i) (g i)) :
    Map φ a (eval dark e t) (eval dark g t) := by
  induction t with
  | var i => exact s i
  | con => exact black_map h _
  | app _ _ f x => exact f e g s _ _ (x e g s)
  | lam _ v =>
    intro x y r
    apply v (extend x e) (extend y g)
    intro _ i
    cases i with
    | vz => exact r
    | vs i => exact s i

theorem map_closed (h : φ none = none) (t : Tm [] a) :
    Map φ a (eval dark nil t) (eval dark nil t) :=
  map_term h t nil nil (fun i => nomatch i)

theorem map_pure (t : Arena.Pure a) (x y : Model a) : Map φ a x y ↔ x = y := by
  induction a with
  | atom i =>
    have e : i = 0 := t
    subst i
    rfl
  | arr a b l r =>
    constructor
    · intro h
      funext u
      exact (r t.2 _ _).mp (h _ _ ((l t.1 u u).mpr rfl))
    · rintro rfl u v h
      cases (l t.1 u v).mp h
      exact (r t.2 _ _).mpr rfl

abbrev Key (D : Ty) := D ⇒ Ans
abbrev Ask (T : Ty) := T ⇒ Ans
abbrev Reader (T D : Ty) := T ⇒ Key D ⇒ Ans

def mark (p : Model D → Bool) (k : Tag) : Model (Key D) :=
  fun x => if p x then k else none

theorem mark_map (t : Arena.Pure D) (h : φ none = none) (p : Model D → Bool) (k : Tag) :
    Map φ (Key D) (mark p k) (mark p (φ k)) := by
  intro x y r
  cases (map_pure t _ _).mp r
  change φ (if p x then k else none) = if p x then φ k else none
  split
  · rfl
  · exact h

theorem mark_none (p : Model D → Bool) : mark p none = black (Key D) := by
  funext x
  change (if p x then (none : Tag) else none) = none
  cases h : p x <;> rfl

theorem ans_dark (t : Tm [] Ans) : eval dark nil t = none :=
  (show none = eval dark nil t from map_closed (φ := fun _ => none) rfl t).symm

end Matching.Adversary.Origin
