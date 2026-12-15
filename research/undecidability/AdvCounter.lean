import Search

/-! # Church numerals and exact recognition in a counter model -/

/-! Ground types, semantic equality and pairing of tests. -/
namespace Matching.Adversary

variable {Γ : Ctx} {a : Ty} {i : Nat}

abbrev O (i : Nat) := Ty.atom i

def K (i : Nat) : Nat → Ty
  | 0 => O i
  | n+1 => O i ⇒ K i n

theorem by_eval {s t : Tm Γ a} (h : ∀ e, eval rigid e s = eval rigid e t) : Conv s t :=
  conv_iff.mpr (by rw [nf,nf,h])

def consTest (t : Tm Γ a) (u : Tm Γ (O i)) : Tm Γ (O i) :=
  .app (.app (.con 1) t) u

theorem cons_code (t : Tm Γ a) (u : Tm Γ (O i)) :
    nf (consTest t u) = .app (O i) (.app a (.con 1) (nf t)) (nf u) := rfl

theorem cons_eq {t t' : Tm Γ a} {u u' : Tm Γ (O i)} :
    Conv (consTest t u) (consTest t' u') ↔ Conv t t' ∧ Conv u u' := by
  simp [conv_iff,cons_code]

end Matching.Adversary

/-! Numerals and unary functions on numerals. -/
namespace Matching.Adversary.Trim

abbrev o := O 0
abbrev U := K 0 1
abbrev C := U ⇒ U
abbrev A := C ⇒ C

end Matching.Adversary.Trim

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

/-! Operations shared by the queue proof and the numerical experiments. -/
namespace Matching.Adversary.Powers

open Trim
variable {Γ : Ctx}

abbrev Tape := Nat → Option Nat

def offset (n : Nat) : Option Nat → Option Nat := Option.map (fun k => n + k)

theorem offset_zero (v) : offset 0 v = v := by cases v <;> simp [offset]

theorem offset_add (m n : Nat) (v) :
    offset m (offset n v) = offset (m + n) v := by
  cases v <;> simp [offset,Nat.add_assoc]

def front (u : Option Nat) (e : Tape) : Tape
  | 0 => u
  | j+1 => e j

def mult : Tm Γ (C ⇒ C ⇒ C) :=
  .lam (.lam (.lam (.app (.var (.vs (.vs .vz))) (.app (.var (.vs .vz)) (.var .vz)))))

def join (s t : Tm Γ C) : Tm Γ C := .app (.app mult s) t

theorem closed_sub {Γ : Ctx} {a : Ty} (t : Tm [] a) (σ : Sub Γ []) :
    sub σ (sub empty t) = t := by
  rw [sub_sub,empty_unique (fun i => sub σ (empty i)) vars,sub_id]

end Matching.Adversary.Powers

/-! A pure data type uses only atom 0. The continuation may also use atom 1. -/

namespace Matching.Adversary.Arena

def Pure : Ty → Prop
  | .atom i => i = 0
  | .arr a b => Pure a ∧ Pure b

abbrev Ans := O 1

end Matching.Adversary.Arena
