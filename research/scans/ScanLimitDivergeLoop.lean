import ScanLimitDivergeSquare

namespace Matching.Scan.Limit

open HOM.Computability (Data Eval)
variable {g : HOM.Computability.Code} {x : Data} {b : Nat → Bool}

def countState (x : Data) (n : Nat) := Data.pair x (Data.nat n)

def advanceCount : HOM.Computability.Code := .pair .left (.pair (.constant .nil) .right)

theorem advance_eval (x : Data) (n : Nat) :
    Eval advanceCount (countState x n) (countState x (n+1)) :=
  .pair .left (.pair .constant .right)

/-- A guard that is true at every counter precludes any finite loop derivation. -/
theorem count_forever (guard : ∀ n, Eval g (countState x n) Data.yes)
    {c : HOM.Computability.Code} {i y : Data} {n : Nat} (run : Eval c i y)
    (code : c = .loop g advanceCount) (start : i = countState x n) : False := by
  induction run generalizing n with
  | done h _ =>
    cases code
    rw [start] at h
    have bad := Eval.unique h (guard n)
    contradiction
  | more _ h _ _ _ ih =>
    cases code
    rw [start] at h
    exact ih rfl (Eval.unique h (advance_eval x n))
  | _ => contradiction

theorem count_iff (guard : ∀ n, Eval g (countState x n) (Data.bit (b n))) :
    (∃ y, Eval (.loop g advanceCount) (countState x 0) y) ↔ ¬ ∀ n, b n = true := by
  constructor
  · rintro ⟨y,run⟩ h
    exact count_forever (x := x) (g := g) (n := 0)
      (fun n => by simpa [h,Data.bit] using guard n) run rfl rfl
  · intro miss
    apply Classical.byContradiction
    intro never
    have later (n : Nat) : ¬ ∃ y, Eval (.loop g advanceCount) (countState x n) y := by
      induction n with
      | zero => exact never
      | succ n ih =>
        rintro ⟨y,run⟩
        cases e : b n with
        | false => exact ih ⟨_,.done (by simpa [e,Data.bit] using guard n)⟩
        | true =>
          exact ih ⟨_,.more (a := .nil) (b := .nil)
            (by simpa [e,Data.bit,Data.yes] using guard n) (advance_eval x n) run⟩
    apply miss
    intro n
    cases e : b n with
    | false => exact False.elim (later n ⟨_,.done (by simpa [e,Data.bit] using guard n)⟩)
    | true => rfl

end Matching.Scan.Limit
