import TwinInput

namespace Matching.Twin

open Examples
open Counting (D R)
open Choice (Duo Want)

variable {Γ : Ctx} {M : Nat → Type}

def add (e : Assignment M Γ) (p : M 0 → M 0) : Assignment M (D :: Γ) :=
  extend (a := D) (D := M) p e

def deeper (e : Assignment M Γ) (p q u v k : M 0 → M 0) : Assignment M (Under Γ) :=
  add (add (add (add (add e p) q) u) v) k

def fourMore (e : Assignment M Γ) (p q u v : M 0 → M 0) :
    Assignment M (D :: D :: D :: D :: Γ) :=
  add (add (add (add e p) q) u) v

abbrev Supply (X : Type) := (X → X) → (X → X) → X
abbrev Call (X : Type) := Supply X → Supply X → X
abbrev make {X : Type} (d : X) (h : X → X) : Supply X := fun r _ => h (r d)

theorem evaluate (C : Constants M) (e : Assignment M Γ) (z : Slots Γ)
    (op : Tm (D :: D :: D :: D :: Γ) Duo) (w : Tm (Under Γ) A) :
    eval C e (step z op w) =
      e z.c (make (C A 0) (e z.h)) fun p q =>
        e z.v (make (C A 0) p) fun u v =>
          eval C (fourMore e p q u v) op
            (fun k => e z.s u k (k (eval C (deeper e p q u v k) w)))
            (fun r => v (r (C A 0))) := rfl

def Given (s : Test) (z : Slots Γ) (e : Assignment Marks Γ) :=
  (∀ h, e z.c (make lost h) = times h) ∧
  (∀ h, e z.v (make lost h) = s.run h) ∧
  e z.y = signal s.side ∧ e z.s = (if s.side then fun p _ => p else fun _ q => q)

variable {s : Test} {z : Slots Γ} {e : Assignment Marks Γ}

theorem Given.more (h : Given s z e) (p q u v k : Unary) :
    Given s (below z) (deeper e p q u v k) := h

theorem eval_place (e : Assignment Marks Γ) (t : Tm [] Want) (y : Var Γ Duo) :
    eval muted e (place true t y) = eval muted dark t (e y) := by
  change eval muted e (ren (Γ := []) (fun j => nomatch j) t) (e y) = _
  rw [eval_ren]
  have h : (fun {a} (j : Var [] a) => @e a (nomatch j)) = @dark := by
    funext _ j; cases j
  rw [h]

theorem select (b : Bool) (p : Unary) (x : Note) :
    (fun k : Unary => (if b then fun p _ => p else fun _ q => q) p k (k x))
      = first b p x := by cases b <;> rfl

theorem interpret (ts : Script) (h : Given s z e) :
    eval muted e (build true ts z) = chain s ts (e z.h) (e z.x) := by
  induction ts generalizing Γ with
  | nil => rfl
  | cons t ts ih =>
    have w (p q u v k) :
        eval muted (deeper e p q u v k) (build true ts (below z)) = chain s ts q (e z.x) :=
      ih (h.more p q u v k)
    have y (p q u v) : fourMore e p q u v (four z.y) = signal s.side := h.2.2.1
    have d : muted A 0 = lost := rfl
    rw [build,evaluate,d]
    erw [chain.eq_2]
    refine congr (h.1 (e z.h)) ?_
    funext p q
    unfold site
    refine congr (h.2.1 p) ?_
    funext u v
    erw [eval_place]
    erw [y]
    apply congrArg (fun (a : Letter R) => eval muted dark t (signal s.side) a (last v))
    refine Eq.trans ?_ (select s.side u _)
    funext k
    exact congr (congrFun (congrFun h.2.2.2 u) k) (congrArg k (w p q u v k))

end Matching.Twin
