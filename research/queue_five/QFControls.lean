import QFMachine
import QFStable

/-! # Empty, blocked and forced-run controls

The negative statements here quantify over every legal open
substitution. No limit on the number of moves is used.
-/

namespace Matching.Adversary.Five

def singleState (ok : Bool) : Queue.Machine 1 where
  start := 0
  final := fun _ => ok
  put := fun _ _ => 0
  get := fun _ _ => 0

def islands (atOne : Bool) : Queue.Machine 2 where
  start := if atOne then 1 else 0
  final := fun i => decide (i = 1)
  put := fun i _ => i
  get := fun i _ => i

def forced (take : Bool) : Queue.Machine 4 where
  start := 0
  final := fun i => decide (i = 2)
  put := fun i b => if i = 0 ∧ b = true then 1 else 3
  get := fun i b => if i = 1 ∧ b = take then 2 else 3

theorem rejects {m : Nat} (M : Queue.Machine m) (R : Fin m → List Bool → Prop)
    (start : R M.start []) (stop : ∀ i, R i [] → M.final i ≠ true)
    (write : ∀ i w b, R i w → R (M.put i b) (w ++ [b]))
    (read : ∀ i w b, R i (b :: w) → R (M.get i b) w) :
    ¬ OpenSolvable (equation M) := by
  rw [← open_reduction]
  have impossible {i w} (h : Queue.Runs M i w) : R i w → False := by
    induction h with
    | stop h => exact fun v => stop _ v h
    | put b _ ih => exact fun v => ih (write _ _ b v)
    | get _ ih => exact fun v => ih (read _ _ _ v)
  exact fun h => impossible h start

theorem empty_board : ¬ OpenSolvable (equation (singleState false)) :=
  rejects _ (fun _ _ => True) trivial (fun _ _ => Bool.false_ne_true)
    (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)

theorem unreachable_stop : ¬ OpenSolvable (equation (islands false)) :=
  rejects _ (fun i _ => i = 0) rfl (by intro i h; subst i; decide)
    (fun _ _ _ h => h) (fun _ _ _ h => h)

def stuck (i : Fin 4) (w : List Bool) :=
  (i = 0 ∧ w = []) ∨ (i = 1 ∧ w = [true]) ∨ i = 3

theorem wrong_bit : ¬ OpenSolvable (equation (forced false)) := by
  refine rejects _ stuck (.inl ⟨rfl,rfl⟩) ?_ ?_ ?_
  · intro i h
    rcases h with ⟨rfl,_⟩|⟨_,h⟩|rfl
    · decide
    · cases h
    · decide
  · intro i w b h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|rfl
    · cases b
      · exact .inr (.inr rfl)
      · exact .inr (.inl ⟨rfl,rfl⟩)
    · exact .inr (.inr rfl)
    · exact .inr (.inr rfl)
  · intro i w b h
    rcases h with ⟨_,h⟩|⟨rfl,h⟩|rfl
    · cases h
    · cases h
      exact .inr (.inr rfl)
    · exact .inr (.inr rfl)

theorem immediate : PureSolvable (equation (singleState true)) :=
  (pure_reduction _).mp (.stop rfl)

theorem positive_start : PureSolvable (equation (islands true)) :=
  (pure_reduction _).mp (.stop rfl)

theorem forced_pair : PureSolvable (equation (forced true)) :=
  (pure_reduction _).mp (.put true (.get (.stop rfl)))

end Matching.Adversary.Five
