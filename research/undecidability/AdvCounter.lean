import AdvPolynomial

/-! A counter that recognizes Church numerals exactly even in the
presence of arbitrary rigid constants. -/
namespace Matching.Adversary.Powers

open Trim

abbrev Counts (_ : Nat) := Option Nat
abbrev Model := Val Counts

variable {Γ : Ctx} {a : Ty} {D : Nat → Type} {X : Type}

def black : (a : Ty) → Model a
  | .atom _ => none
  | .arr _ b => fun _ => black b

def dark : Constants Counts := fun a _ => black a

def up : Option Nat → Option Nat := Option.map Nat.succ

def power (f : X → X) : Nat → X → X
  | 0, x => x
  | n+1, x => f (power f n x)

def count (n : Nat) : Model C := fun f => power f n

def word (f : Tm Γ U) (x : Tm Γ o) : Nat → Tm Γ o
  | 0 => x
  | n+1 => .app f (word f x n)

def numeral (n : Nat) : Tm Γ C := .lam (.lam (word (.var (.vs .vz)) (.var .vz) n))

theorem eval_word (K : Constants D) (e : Assignment D Γ) (f : Tm Γ U) (x : Tm Γ o) (n : Nat) :
    eval K e (word f x n) = power (X := D 0) (eval K e f) n (eval K e x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (eval K e f) ih

theorem eval_numeral (K : Constants D) (e : Assignment D Γ) (n : Nat)
    (f : D 0 → D 0) (x : D 0) :
    eval K e (numeral n) f x = power f n x := by
  exact eval_word K (extend (a := o) x (extend (a := U) f e))
    (.var (.vs .vz)) (.var .vz) n

def nil : Assignment Counts [] := fun x => nomatch x

def observe (t : Tm [] C) : Option Nat := eval dark nil t up (some 0)

theorem numeral_read (n : Nat) : observe (numeral n) = some n := by
  rw [observe,eval_numeral]
  induction n with
  | zero => rfl
  | succ n ih => rw [power,ih]; rfl

/-- If the counter has a value, the tree must be that exact iterate. -/
def measures (f : Spine → Spine) (x : Spine) : (a : Ty) → Model a → Obj a → Prop
  | .atom _, v, t => ∀ n, v = some n → t = power f n x
  | .arr a b, u, v => ∀ y z, measures f x a y z → measures f x b (u y) (v z)

variable {f : Spine → Spine} {x : Spine}

theorem dark_related (a : Ty) (v : Obj a) : measures f x a (black a) v := by
  induction a with
  | atom => exact fun _ h => nomatch h
  | arr _ _ _ ih => exact fun _ _ _ => ih _

theorem measures_term (t : Tm Γ a) (e : Assignment Counts Γ) (g : Assignment Tree Γ)
    (h : ∀ {b} (j : Var Γ b), measures f x b (e j) (g j)) :
    measures f x a (eval dark e t) (eval rigid g t) := by
  induction t with
  | var j => exact h j
  | con => exact dark_related _ _
  | app _ _ ih k => exact ih e g h _ _ (k e g h)
  | lam _ ih =>
    intro u v p
    apply ih (extend u e) (extend v g)
    intro _ j
    cases j with
    | vz => exact p
    | vs i => exact h i

theorem recognize {t : Tm [] C} {n : Nat} :
    observe t = some n ↔ Conv t (numeral n) := by
  constructor
  · intro h
    apply by_eval
    intro e
    funext f x
    erw [eval_numeral]
    have s : measures f x U up f := by
      intro y z p k m
      cases y with
      | none => cases m
      | some j =>
        change some (j+1) = some k at m
        cases m
        exact congrArg f (p j rfl)
    have b : measures f x o (some 0) x := by
      intro j v
      cases v
      rfl
    exact measures_term t nil e (f := f) (x := x) (fun i => nomatch i) _ _ s _ _ b n h
  · intro h
    unfold observe
    rw [h.semantic dark]
    exact numeral_read _

end Matching.Adversary.Powers
