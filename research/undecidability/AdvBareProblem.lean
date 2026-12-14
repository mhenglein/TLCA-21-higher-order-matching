import AdvBareOps
import AdvReduction

/-! The two sides use no rigid constants and all types in the
derivations are over the two designated atoms. -/
namespace Matching.Adversary.Arena.Code

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}
open Powers (Counts numeral)
variable {Γ Δ : Ctx} {a b : Ty}
variable {B : Board (Fin d)} {P : Palette (Fin d)} {z : Tm [] (Goal (Box d))}
  {v : Results d 1} {f : Wires (Fin d) 1}


theorem bare_cons (p : Two a) : Bare (consOp (Γ := Γ) (a := a)) :=
  ⟨p,two_bundle p,⟨p,two_ans,two_ans⟩,two_ans,⟨True.intro,True.intro⟩,
     ⟨True.intro,True.intro⟩,True.intro⟩

theorem bare_bundle {f : X → Tm Γ a} (p : Two a) (h : ∀ i, Bare (f i)) (l) :
    Bare (bundle f l) := by
  induction l with
  | nil => exact ⟨⟨p,two_ans,two_ans⟩,two_ans,True.intro⟩
  | cons i _ ih => exact ⟨⟨bare_cons p,h i⟩,ih⟩

theorem bare_call (B : Board (Fin d)) (P : Palette (Fin d)) (r : Row (Fin d) 1)
    {x : Tm Γ (Unknown d)} (q : Bare x) : Bare (call B P r x) :=
  ⟨⟨⟨⟨⟨q,bare_token _ _⟩,bare_halt _ _⟩,bare_action _ _ _ _ _⟩,bare_action _ _ _ _ _⟩,
    bare_action _ _ _ _ _⟩

theorem bare_body_test (B : Board (Fin d)) (P : Palette (Fin d)) (i) :
    Bare (testBody B P i) := by
  refine ⟨two_unknown d,⟨two_C,two_ans⟩,?_,two_A,True.intro,True.intro,bare_numeral _⟩
  apply bare_call
  exact True.intro

theorem bare_left (B : Board (Fin d)) (P : Palette (Fin d)) (i) :
    Bare (leftTest B P i) :=
  ⟨bare_sub (bare_body_test B P i) (fun i => nomatch i),True.intro⟩

theorem bare_right (i : Trial (Fin d)) :
    Bare (rightTest i) := ⟨⟨two_C,two_ans⟩,True.intro,bare_numeral _⟩

def PureInput (Q : Problem) :=
  Q.alphabet = [] ∧ ContextTwo Q.unknowns ∧ Two Q.result ∧ AllTwo Q.lhs ∧ AllTwo Q.rhs

theorem singleton_two (d : Nat) : ContextTwo [Unknown d] := by
  intro a i
  cases i with
  | vz => exact two_unknown _
  | vs j => cases j

theorem empty_two : ContextTwo [] := fun i => nomatch i

theorem pure_equation (B : Board (Fin d)) (P : Palette (Fin d)) :
    PureInput (equation B P) := by
  have l := bare_bundle two_target (bare_left B P) (trials B P)
  have r := bare_bundle two_target bare_right (trials B P)
  refine ⟨?_,singleton_two d,two_bundle two_target,all_two l (singleton_two d),all_two r empty_two⟩
  change symbols (bundle (leftTest B P) (trials B P)) ++ symbols (bundle rightTest (trials B P)) = []
  rw [no_symbol l,no_symbol r]
  rfl

theorem pure_input (M : Queue.Machine m) : PureInput (instanceOf M) :=
  pure_equation _ _

end Matching.Adversary.Arena.Code
