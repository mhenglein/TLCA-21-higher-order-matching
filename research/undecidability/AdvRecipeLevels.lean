import AdvRecipe

/-! The expressions reduce to exactly the wire tests in the comparison proof. -/
namespace Matching.Adversary.Arena.Code

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}

def levels (s t : Port D) (w : Children D) : Algebra D Level :=
  ⟨one,two,Level.mul,s,t,w⟩

variable {s t : Port D} {w : Children D} {x : Level}

theorem use_chain (l : List (D × D)) :
    use (levels s t w) x (chain .seed l) = sequence w l x := by
  induction l with
  | nil => rfl
  | cons i _ h => exact congrArg (w i) h

theorem use_all (l : List (D × D)) :
    use (levels s t w) x (all l) = product w l x := by
  induction l with
  | nil => rfl
  | cons i _ h => exact congrArg ((w i x).mul) h

theorem use_cell (f : Option (Bool → D × D)) :
    use (levels s t w) x (cell f) = entry w f x := by
  cases f <;> rfl

variable [DecidableEq D] {B : Board D} {P : Palette D}

def Call (z : Algebra D Level) (x : Level)
    (f : (D → Recipe D) → Recipe D) (g : Port D) :=
  ∀ a, use z x (f a) = g (fun i => use z x (a i))

omit [DecidableEq D] in
theorem left : Call (levels s t w) x .left s := fun _ => rfl
omit [DecidableEq D] in
theorem right : Call (levels s t w) x .right t := fun _ => rfl

theorem outside_eq {f g} (h : Call (levels s t w) x f g) (c) :
    use (levels s t w) x (outside f c) = other c g two := by
  rw [outside,h]
  apply congrArg g
  funext i
  unfold rest
  by_cases e : i = c
  · rw [if_pos e,if_pos e]; rfl
  · rw [if_neg e,if_neg e]; rfl

theorem both_eq {f g} (h : Call (levels s t w) x f g) (c) :
    use (levels s t w) x (both f c) = paired c g := by
  rw [both,h]
  apply congrArg g
  funext i
  unfold only
  by_cases e : i = c
  · rw [if_pos e,if_pos e]; exact outside_eq h c
  · rw [if_neg e,if_neg e]; rfl

theorem finish_eq (B : Board D) (m : Mode D) :
    use (levels s t w) x (finish B m) = stopAt B m s x := by
  cases m with
  | high | low | kill | mix => rfl
  | same c => exact congrArg (x.mul) (outside_eq left c)
  | group c => exact congrArg (x.mul) (both_eq left c)
  | game b =>
    apply congrArg s
    funext i
    dsimp only
    cases (B.game b).accept i <;> rfl

theorem visit_eq (B : Board D) (P : Palette D) (a) (m : Mode D) :
    use (levels s t w) x (visit B P a m) = stepAt B P a m s t w x := by
  cases m with
  | high | low | kill => rfl
  | mix =>
    apply congrArg s
    funext _
    apply congrArg t
    funext _
    exact use_chain _
  | same c =>
    exact congrArg (fun z => (x.mul z).mul (w (c,c) x))
      (congr (congrArg Level.mul (outside_eq left c)) (outside_eq right c))
  | group c =>
    exact congr (congrArg Level.mul (congrArg (x.mul)
      (congr (congrArg Level.mul (both_eq left c)) (both_eq right c)))) (use_all _)
  | game b =>
    apply congrArg s
    funext _
    apply congrArg t
    funext _
    exact use_cell _

end Matching.Adversary.Arena.Code
