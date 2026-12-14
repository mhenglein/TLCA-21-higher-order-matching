import AdvThue

/-! Rules with empty sides, and a target that uses a symbol the
initial word and all right sides lack. These checks use the uniform
reduction without expanding its large equations. -/
namespace Matching.Adversary.Source

open Queue (Machine Runs acceptsQueue)
variable {m n : Nat} {X Y : Type}


theorem symbols_closed {R : Rules} {x y : Word} (h : Reaches R x y) :
    y ⊆ symbols R x := by
  have aux : ∀ {a b : Word}, Path (Step R) a b → a ⊆ symbols R x → b ⊆ symbols R x := by
    intro a b k
    induction k with
    | stop => exact fun f => f
    | next t _ ih => exact fun f => ih (step_closed t f)
  exact aux h (List.subset_append_left _ _)

theorem empty_sides : Reaches [([],[2]),([1],[])] [0,1] [0,2] := by
  refine .next (y := [0,2,1]) ?_ (.next ?_ .stop)
  · exact ⟨[0],[1],([],[2]),by simp,rfl,rfl⟩
  · exact ⟨[0,2],[],([1],[]),by simp,rfl,rfl⟩

theorem positive :
    Arena.Code.PureSolvable (translate [([],[2]),([1],[])] [0,1] [0,2]) :=
  (pure_reduction _ _ _).mp empty_sides

theorem negative :
    ¬ Matching.OpenSolvable (translate [([],[2]),([1],[])] [0,1] [0,3]) := by
  intro h
  have k := symbols_closed ((open_reduction _ _ _).mpr h)
  have bad := k (show 3 ∈ ([0,3] : Word) by simp)
  simp [symbols] at bad

end Matching.Adversary.Source
