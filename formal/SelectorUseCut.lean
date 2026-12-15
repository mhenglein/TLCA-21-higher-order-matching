import SelectorUsePlan

namespace Matching.SelectorUse

open Profile (Mask Keeps full)
open Visit (size positive both_sizes)

open Profile (left enable left_le)

variable {Γ : Ctx} {A : Sig} {a : Ty} {s : Seen Γ}
  {d : Nat} {x : Var Γ a} {r : Option (Pick a)}

theorem cut (o : a.order = 2) (r : Option (Pick a)) : Cost A 0 (value Γ r) := by
  cases r with
  | some p => exact .proj p (.refl _)
  | none =>
    cases a with
    | atom => cases o
    | arr => exact .zero (.refl _)

theorem again (o : a.order = 2) (c : s x = some r) :
    Plan A s d 1 false .plain (.var x) (gate d r (fun _ => .var x)) := by
  constructor
  · rfl
  · intro L
    have b := left_le L d
    have v : size (.var x) = 1 := rfl
    unfold gate
    by_cases u : d ∈ L
    · rw [ite_eq_left u] at b
      rw [ite_eq_left (show enable L d = true from decide_eq_true u)]
      exact ⟨1,Cost.plain ⟨_,.refl _,.var _,trivial,Nat.le_refl _⟩,by omega⟩
    · rw [ite_eq_right u] at b
      rw [ite_eq_right (show enable L d ≠ true from fun y => u (of_decide_eq_true y))]
      exact ⟨0,cut o r,by omega⟩
  · change Checked _ _ _
    intro Δ e h
    apply Flow.plain
    apply (h.openAt x r c d).change
    intro m
    unfold given gate
    split
    · exact .refl _
    · rw [sub_value]
      exact .refl _

end Matching.SelectorUse
