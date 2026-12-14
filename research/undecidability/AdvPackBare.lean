import AdvPackTarget

/-! Constant-free matching against a single fixed term at order three. -/
namespace Matching.Adversary.Arena.Code.Pack

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}
open Powers (Counts numeral)
variable {Γ Δ : Ctx} {a b : Ty}
variable {B : Board (Fin d)} {P : Palette (Fin d)} {z : Tm [] (Goal (Box d))}
  {v : Results d 1} {f : Wires (Fin d) 1}

theorem bare_step (k : Kind) {h : Tm Γ A} {x : Tm Γ C} (p : Bare h) (q : Bare x) :
    Bare (stepTm k h x) := by
  have a : Bare (markTm k h) := ⟨p,bare_numeral _⟩
  have r : Bare (nextTm k h x) := by
    cases k
    · exact q
    · exact q
    · exact ⟨p,q⟩
  exact bare_pass a (bare_join (bare_join a a) r)

theorem bare_link (k : Kind) : Bare (link (Γ := Γ) k) :=
  ⟨two_out,two_target,⟨two_C,two_ans⟩,True.intro,two_A,True.intro,two_C,True.intro,
    bare_step k True.intro True.intro⟩

theorem bare_collect (B : Board (Fin d)) (P : Palette (Fin d)) (l) :
    Bare (collect B P l) := by
  induction l with
  | nil => exact ⟨⟨two_C,two_ans⟩,True.intro,bare_numeral _⟩
  | cons i l ih => exact ⟨⟨bare_link _,bare_call _ _ _ True.intro⟩,ih⟩

theorem two_result : Two Result := ⟨two_U,two_o,⟨two_o,two_ans⟩,two_ans⟩

theorem bare_readout : Bare (readout (Γ := Γ)) :=
  ⟨two_target,two_U,two_o,⟨two_o,two_ans⟩,True.intro,two_C,True.intro,
    ⟨True.intro,True.intro⟩,True.intro⟩

theorem bare_answer2 : Bare answer2 :=
  ⟨two_U,two_o,⟨two_o,two_ans⟩,True.intro,True.intro,True.intro,True.intro⟩

theorem pure_packed (B : Board (Fin d)) (P : Palette (Fin d)) : PureInput (packed B P) := by
  have l : Bare (.app readout (collect B P (script B P))) :=
    ⟨bare_readout,bare_collect _ _ _⟩
  refine ⟨?_,singleton_two d,two_result,all_two l (singleton_two d),
    all_two bare_answer2 empty_two⟩
  change symbols (.app readout (collect B P (script B P))) ++ symbols answer2 = []
  rw [no_symbol l,no_symbol bare_answer2]
  rfl

def Restricted (Q : Problem) :=
  PureInput Q ∧ (∃ a, Q.unknowns = [a] ∧ a.order = 8) ∧
    Q.result = Result ∧ Q.result.order = 3 ∧ HEq Q.rhs answer2

theorem fixed_shape (M : Queue.Machine m) : Restricted (fixed M) :=
  ⟨pure_packed _ _,⟨_,rfl,unknown_order _⟩,rfl,rfl,HEq.rfl⟩

theorem fixed_all (M : Queue.Machine m) :
    Restricted (fixed M) ∧ (Solvable (fixed M) ↔ PureSolvable (fixed M)) ∧
      (Solvable (fixed M) ↔ OpenSolvable (fixed M)) :=
  ⟨fixed_shape M,(fixed_reduction M).symm.trans (pure_fixed M),(Matching.open_iff _).symm⟩

end Matching.Adversary.Arena.Code.Pack
