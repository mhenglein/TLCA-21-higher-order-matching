import AdvQueueReduction

/-! Without the witness restriction every constructed instance is
positive, including ones built from machines with no final state. -/
namespace Matching.Adversary.Queue

open Trim
variable {m N : Nat} {S : Ty}

def bypass (S : Ty) : Tm [] (X S) := .lam (.lam (.lam (.lam (.lam I))))

theorem ignores (g : Ops S) (s : Tm [] S) (x : Tm [] C) :
    Conv (.app (.app (invoke g (bypass S)) s) x) x := by
  apply by_eval
  intro e
  rfl

theorem bypassGame {α : Type} (r : Representation α N) (g : Game α) :
    Powers.fixes (.app (gameTest r g) (bypass _)) := by
  rw [Colours.respects (game_apply _ _ _),checks_one]
  exact ignores _ _ _

theorem every_machine (M : Machine m) :
    Solves (matching M) (push (bypass (Q m)) empty) := by
  apply (packed _ _ _).mpr
  constructor
  · exact fun r _ => ⟨ignores _ _ _,ignores _ _ _⟩
  · rw [games,List.forall_mem_cons,List.forall_mem_cons]
    exact ⟨bypassGame _ _,bypassGame _ _,fun _ h => nomatch h⟩

def reject : Machine 1 := ⟨0,fun _ => false,fun s _ => s,fun s _ => s⟩

theorem no_run (s : Fin 1) (q : List Bool) : ¬ Runs reject s q := by
  intro h
  induction h with
  | stop e => exact Bool.false_ne_true e
  | put _ _ ih => exact ih
  | get _ ih => exact ih

theorem mismatch : ¬ admitsScript reject ∧ Solvable (matching reject) :=
  ⟨fun h => no_run _ _ ((reduction reject).mpr h),_,every_machine reject⟩

end Matching.Adversary.Queue
