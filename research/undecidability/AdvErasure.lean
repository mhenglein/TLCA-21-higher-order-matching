import AdvCalibration

/-! A closed C argument with no numeral value can be replaced by
Church one in every context that produced a numeral. -/
namespace Matching.Adversary.Powers

open Trim

variable {a : Ty} {Γ : Ctx}

def compare (P : Nat → Prop) : (a : Ty) → Model a → Model a → Prop
  | .atom _, x, y => x = none → ∀ n, y = some n → P n
  | .arr a b, f, g => ∀ x y, compare P a x y → compare P b (f x) (g y)

theorem black_compare (P : Nat → Prop) (a : Ty) : compare P a (black a) (black a) := by
  induction a with
  | atom => exact fun _ _ h => nomatch h
  | arr _ _ _ ih => exact fun _ _ _ => ih

theorem compare_term (P : Nat → Prop) (t : Tm Γ a) (e g : Assignment Counts Γ)
    (h : ∀ {b} (j : Var Γ b), compare P b (e j) (g j)) :
    compare P a (eval dark e t) (eval dark g t) := by
  induction t with
  | var j => exact h j
  | con => exact black_compare _ _
  | app _ _ ih k => exact ih e g h _ _ (k e g h)
  | lam _ ih =>
    intro u v p
    apply ih (extend u e) (extend v g)
    intro _ j
    cases j with
    | vz => exact p
    | vs i => exact h i

/-- The second counter can recover from failure of the first one
only by applying a function that discards its argument. -/
theorem recover (t : Tm [] C) (h : observe t = none) (f : Spine → Spine) (x : Spine) :
    measures f x C (eval dark nil t) (eval rigid reflectVars (one (Γ := []))) := by
  intro p g r a b _ n m
  let P (i : Nat) := ∀ z, g z = power f i x
  have k : compare P U up p := by
    intro v w s e j u
    have d : v = none := by cases v with
      | none => rfl
      | some => cases e
    cases w with
    | none => exact fun z => r none z (fun _ h => nomatch h) j u
    | some i =>
      have l := s d i rfl
      have q := r (some i) (power f i x) (fun _ h => by cases h; rfl) j u
      exact fun z => (l z).trans ((l _).symm.trans q)
  have init : compare P o (some 0) a := fun h => nomatch h
  exact compare_term P t nil nil (fun i => nomatch i) _ _ k _ _ init h n m b

/-- No restrictions on the closed context or its use of the argument. -/
theorem erase (e : Tm [] A) (t : Tm [] C) (h : observe t = none) {n : Nat}
    (p : Conv (.app e t) (numeral n)) : Conv (.app e one) (numeral n) := by
  apply conv_iff.mpr
  have r : eval rigid reflectVars (.app e one) =
      eval rigid reflectVars (numeral (Γ := []) n) := by
    funext f x
    erw [eval_numeral]
    have s : measures f x U up f := by
      intro y z q k m
      cases y with
      | none => cases m
      | some j =>
        change some (j+1) = some k at m
        cases m
        exact congrArg f (q j rfl)
    have b : measures f x o (some 0) x := fun j v => by cases v; rfl
    exact measures_term e nil reflectVars (f := f) (x := x) (fun i => nomatch i)
      _ _ (recover t h f x) _ _ s _ _ b n (recognize.mpr p)
  unfold nf
  rw [r]

end Matching.Adversary.Powers
