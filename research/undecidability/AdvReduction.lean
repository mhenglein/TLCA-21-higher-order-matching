import AdvProblem
import AdvControlResult

/-! Reduce the queue problem to ordinary positive matching.
Both endpoints quantify over all terms permitted by the repository. -/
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

theorem test_iff (B : Board (Fin d)) (P : Palette (Fin d))
    (σ : Sub [Unknown d] []) (i) :
    Conv (sub σ (leftTest B P i)) (rightTest i) ↔
    execute (engine B P) (eval dark nil (σ .vz)) i.row (readAt i.input) = some i.goal.num := by
  rw [test_sub,rightTest,← recognizeEnd,eval_probe]

theorem solve_iff (B : Board (Fin d)) (P : Palette (Fin d))
    (σ : Sub [Unknown d] []) :
    Solves (equation B P) σ ↔ Accepted B P (σ .vz) := by
  change Conv (sub σ (bundle (leftTest B P) (trials B P))) (bundle rightTest (trials B P)) ↔ _
  rw [sub_bundle,bundle_iff]
  exact forall_congr' fun _ => forall_congr' fun _ => test_iff B P σ _

theorem board_equation (B : Board (Fin d)) (P : Palette (Fin d)) :
    common B ↔ Solvable (equation B P) := by
  constructor
  · rintro ⟨p,h⟩
    exact ⟨push (witness _ p) empty,(solve_iff _ _ _).mpr (win_accepted p h)⟩
  · rintro ⟨σ,h⟩
    exact accept_win (extract_control (valid B P) _) ((solve_iff B P σ).mp h)

theorem reduction (M : Queue.Machine m) :
    Queue.acceptsQueue M ↔ Solvable (instanceOf M) :=
  (board_iff M).trans (board_equation (board M) (canonical (m+6)))

theorem open_reduction (M : Queue.Machine m) :
    Queue.acceptsQueue M ↔ OpenSolvable (instanceOf M) :=
  (reduction M).trans (Matching.open_iff _).symm

end Matching.Adversary.Arena.Code
