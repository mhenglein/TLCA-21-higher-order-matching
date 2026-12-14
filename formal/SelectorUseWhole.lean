import SelectorUseBundle

namespace Matching.SelectorUse

open Profile (Mask Keeps full)
open Visit (size positive both_sizes)

open RepeatHead (total Accepted Smallest)
open Profile (enable left)
open Visibility (heads)

variable {P : Problem} {σ : Candidate P}

/-- One list of indices for the entire equation. Shared calls
use the same choices, even at different actual arguments. -/
theorem shrink (h : Accepted P σ) :
    ∃ υ, Accepted P υ ∧ total size υ + total count σ < total size σ + heads (nf P.rhs) := by
  obtain ⟨τ,q⟩ := build σ h.2 0
  obtain ⟨L,k,w⟩ := (term P.lhs τ q.safe).support
  have e : sub (τ full) P.lhs = sub σ P.lhs :=
    congrArg (fun f : Sub P.unknowns [] => sub f P.lhs) q.original
  rw [e] at k w
  rw [Conv.same_nf h.1] at k
  have s : Conv (sub (τ (enable L)) P.lhs) P.rhs :=
    (w _ (fun _ l => decide_eq_true l)).symm.trans h.1
  obtain ⟨υ,b,g,r⟩ := q.shrink L
  have a : left L 0 ≤ L.length := List.length_filter_le _ _
  have less := Nat.lt_of_le_of_lt r (Nat.add_lt_add_left (Nat.lt_of_le_of_lt a k) _)
  exact ⟨υ,⟨(sub_congr _ _ _ g).symm.trans s,b⟩,
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) less⟩

/-- All first-order operations together, including projections
with inputs of different sorts. -/
theorem whole (h : Smallest P σ) : total count σ < heads (nf P.rhs) := by
  obtain ⟨υ,g,w⟩ := shrink h.1
  exact Nat.lt_of_add_lt_add_left (Nat.lt_of_le_of_lt (Nat.add_le_add_right (h.2 _ g) _) w)

theorem exists_bounded (h : Solvable P) :
    ∃ σ, Accepted P σ ∧ total count σ < heads (nf P.rhs) := by
  obtain ⟨σ,g⟩ := RepeatHead.exists_smallest h
  exact ⟨σ,g.1,whole g⟩

end Matching.SelectorUse
