import AdvBareProblem
import AdvScope

/-! Positive instances have constant-free solutions over the same
two atoms. Negative instances reject even arbitrary open solutions. -/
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


theorem bare_program (p : Plan n) (s : Frame Γ (Box d) n) : Bare (program s p) := by
  induction p generalizing Γ with
  | stop => exact ⟨True.intro,True.intro⟩
  | step _ _ _ _ ih =>
    exact ⟨⟨⟨True.intro,True.intro⟩,True.intro⟩,two_box d,two_box d,ih (descend s)⟩

theorem bare_witness (p : Plan 1) (d) : Bare (witness (Box d) p) := by
  have k : Bare (firstCall (Box d) p) :=
    ⟨two_box d,two_box d,two_obs,bare_program p _,True.intro⟩
  exact ⟨two_box d,two_halt d,two_step d,two_step d,two_step d,two_obs,
    ⟨⟨⟨True.intro,True.intro⟩,True.intro⟩,k⟩,True.intro⟩

def PureSolvable (Q : Problem) := ∃ σ : Candidate Q,
  Solves Q σ ∧ ∀ {a} (i : Var Q.unknowns a), AllTwo (σ i) ∧ symbols (σ i) = []

theorem pure_implies {Q : Problem} (h : PureSolvable Q) : Solvable Q :=
  ⟨_,h.choose_spec.1⟩

theorem pure_solution (h : common B) (P : Palette (Fin d)) :
    PureSolvable (equation B P) := by
  obtain ⟨p,q⟩ := h
  refine ⟨push (witness (Box d) p) empty,(solve_iff _ _ _).mpr (win_accepted p q),?_⟩
  intro a i
  change Var [Unknown d] a at i
  cases i with
  | vz => exact ⟨all_two (bare_witness p d) empty_two,no_symbol (bare_witness p d)⟩
  | vs j => cases j

theorem pure_reduction (M : Queue.Machine m) :
    Queue.acceptsQueue M ↔ PureSolvable (instanceOf M) :=
  ⟨fun h => pure_solution ((board_iff M).mp h) _,fun h => (reduction M).mpr (pure_implies h)⟩

theorem all_conventions (M : Queue.Machine m) :
    PureInput (instanceOf M) ∧
    (PureSolvable (instanceOf M) ↔ Solvable (instanceOf M)) ∧
    (Solvable (instanceOf M) ↔ OpenSolvable (instanceOf M)) :=
  ⟨pure_input M,(pure_reduction M).symm.trans (reduction M),(Matching.open_iff _).symm⟩

end Matching.Adversary.Arena.Code
