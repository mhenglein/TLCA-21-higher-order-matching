import AdvEquation
import AdvExamples

/-! Dudenhefner, Example 2.20. The two rules 00 -> 10 and 01 -> 11
are a single schema on the Boolean alphabet. -/
namespace Matching.Adversary.Source

open Equation _root_.Matching.Adversary.Examples

inductive Steps : List Bool → List Bool → Prop
  | refl (w) : Steps w w
  | add {u} (pre post : List Bool) (letter : Bool) :
      Steps u (pre ++ (false :: letter :: post)) →
      Steps u (pre ++ (true :: letter :: post))

theorem invariant {u v} (h : Steps u v) : u.getLast? = v.getLast? := by
  induction h with
  | refl => rfl
  | add pre post c _ ih =>
    refine ih.trans ?_
    simp [List.getLast?_append]

theorem last (x : Bool) (n : Nat) : (List.replicate (n+1) x).getLast? = some x := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ] using ih

def reaches := ∃ n, Steps (List.replicate (n+1) false) (List.replicate (n+1) true)

theorem negative_source : ¬ reaches := by
  rintro ⟨n,h⟩
  have v := invariant h
  rw [last,last] at v
  cases v

/-- Example 2.20 fails on the source side. Its translated βη equation
succeeds regardless of the contents of the three ignored tuples. -/
theorem mismatch (f h g : Supply 0 6 2) :
    ¬ reaches ∧ Solvable (equation six f h g) :=
  ⟨negative_source,all_systems six f h g⟩

end Matching.Adversary.Source
