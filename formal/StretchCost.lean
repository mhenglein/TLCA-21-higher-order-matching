import StretchFormal

namespace Matching.StretchOps

open Callback
open TraceCut (Trial)
open Visibility (heads)

def Smaller : (a : Ty) → Point a → Point a → Prop
  | .atom _, x, y => x.1.size ≤ y.1.size
  | a ⇒ b, f, g => ∀ x y, Smaller a x y → Smaller b (ap f x) (ap g y)

variable {Γ : Ctx} {a b : Ty} {i : Nat} {e f : Env Γ}

theorem smaller_view (a : Ty) :
    (∀ x y : Cell, x.1.size ≤ y.1.size → Smaller a (up a false x) (up a false y)) ∧
    (∀ x y, Smaller a x y → (down a x).1.size ≤ (down a y).1.size) := by
  induction a with
  | atom => exact ⟨fun _ _ h => h,fun _ _ h => h⟩
  | arr a b ih iu =>
    constructor
    · intro x y h u v q
      exact iu.1 (attach false a x (down a u)) (attach false a y (down a v))
        (Nat.succ_le_succ (Nat.add_le_add h (ih.2 _ _ q)))
    · intro x y h
      exact iu.2 _ _ (h _ _ (ih.1 (plain (fun _ => .var 0)) _ (Nat.le_refl _)))

theorem smaller_value (t : Tm Γ a) (h : ∀ {a} (j : Var Γ a), Smaller a (e j) (f j)) :
    Smaller a (value false e t) (value false f t) := by
  induction t with
  | var x => exact h x
  | con j => exact (smaller_view _).1 (plain (fun _ => .con j)) _ (Nat.le_refl _)
  | app _ _ ih iu => exact ih h _ _ (iu h)
  | lam _ ih =>
    intro u v g
    rw [value_lam,value_lam]
    apply ih
    intro _ x
    cases x with
    | vz => exact g
    | vs x => exact h x

theorem smaller_formal (p : Trial Γ) (t : Tm Γ (O i)) :
    heads (nf (sub (abstractGround p).give t)) ≤ heads (nf (sub p.give t)) := by
  rw [← size_nf,← size_nf,value_sub,value_sub]
  apply Nat.succ_le_succ
  apply (smaller_view _).2
  apply smaller_value
  intro a x
  change Smaller a (onTrial (abstractGround p) x) (onTrial p x)
  cases a with
  | atom => exact Nat.zero_le _
  | arr =>
    have eq : onTrial (abstractGround p) x = onTrial p x := saved p x
    rw [eq]
    exact smaller_value (p.give x) (fun y =>
      (smaller_view _).1 (plain (fun _ => .var y.level)) _ (Nat.le_refl _))

theorem lighter (p : Trial Γ) (t : Tm Γ (O i)) :
    costOf (nf (sub (abstractGround p).give t)) ≤ costOf (nf (sub p.give t)) := by
  have q := Nat.sub_le_sub_right (smaller_formal p t) 1
  have h := Nat.mul_le_mul q q
  exact Nat.add_le_add (Nat.add_le_add h h) q

end Matching.StretchOps
