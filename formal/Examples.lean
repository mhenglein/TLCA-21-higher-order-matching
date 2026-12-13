import Retraction

namespace Matching.Examples

abbrev A := Ty.atom 0
abbrev B := Ty.atom 1

def twoSorts := retractProblem A (B ⇒ A)
def mismatch := retractProblem A B
def erased := retractProblem A A

theorem twoSorts_yes : Solvable twoSorts :=
  (retract_iff _ _).mp (projection A B)
theorem mismatch_no : ¬ Solvable mismatch :=
  fun h => distinct_atoms ((retract_iff _ _).mpr h)
theorem erased_yes : Solvable erased := (retract_iff _ _).mp (self A)

theorem no_at_any_depth (n : Nat) : search mismatch n = false := by
  cases h : search mismatch n with
  | false => rfl
  | true => exact False.elim (mismatch_no (search_sound h))

/-- Keep the fresh probe bound in the equation. A solution cannot name it. -/
abbrev X := (A ⇒ A) ⇒ A

def probe : Problem where
  unknowns := [X]
  result := A ⇒ A
  lhs := .lam (.app (.var (.vs .vz)) (.lam (.var (.vs .vz))))
  rhs := ident A []

def witness : Tm [] X := .lam (.app (.var .vz) (.con 0))
theorem probe_yes : Solves probe (push witness empty) := check_iff.mp (by decide)

/-- The tree with no branching application in the body cannot solve the
    probe equation. The serial number is arbitrary, including non-input constants. -/
theorem no_constant (k : Nat) :
    ¬ Solves probe (push (.lam (.con k)) empty) := by
  intro h
  have e := Conv.same_nf h
  change Code.lam (.con k) = Code.lam (.var 0) at e
  cases e

theorem no_tiny {t : Tm [] X} (l : Long t) (d : depth t ≤ 2) :
    ¬ Solves probe (push t empty) := by
  cases l with
  | lam h =>
    cases h with
    | base h =>
      rename_i body
      cases body with
      | var i => cases i with | vs i => cases i
      | con i => exact no_constant i
      | app f s =>
        have t := Nat.le_of_succ_le_succ d
        have k : depth s ≤ 0 := Nat.le_of_succ_le_succ (Nat.max_le.mp t).2
        exact False.elim ((Nat.not_le_of_gt (depth_pos s)) k)

theorem probe_depth : depth witness = 3 := rfl
theorem first_hit : search probe 2 = false ∧ search probe 3 = true := by decide
theorem twoSorts_hit : search twoSorts 2 = false ∧ search twoSorts 3 = true := by decide

example : check (Tm.con 7 : Tm [] (A ⇒ B))
    (.lam (.app (.con 7) (.var .vz))) = true := by decide
example : check (.con 8 : Tm [] (A ⇒ B))
    (.lam (.app (.con 7) (.var .vz))) = false := by decide

end Matching.Examples
