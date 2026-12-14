import VisitLinear

namespace Matching.Visit

open Examples Twin
open Matching.Callback (Matches InRange Limited)

theorem together {u v : Tm Params A} (p : Works u) (q : Works v) :
    Matches group u v := by
  intro r m
  simp only [group,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with (rfl|rfl|rfl|rfl)
  · exact (p.1 .order).trans (q.1 .order).symm
  · exact (p.1 .count).trans (q.1 .count).symm
  · exact (p.1 .other).trans (q.1 .other).symm
  · exact p.2.trans q.2.symm

theorem twin_range : InRange 2 Params := by
  intro a m
  simp only [Params,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with (rfl|rfl|rfl|rfl|rfl|rfl) <;>
    simp only [K,Counting.R,Counting.D,A,Limited] <;> decide

/-- The fixed ordered trials admit arbitrarily deep witnesses.
The spare alphabet admits a minimum with a short route. -/
theorem twins (n : Nat) :
    TraceCut.Ordered 0 group ∧ Long (original (n+1)) ∧ Ground.expense (original (n+1)) = 5*(n+1) ∧
    Works (original (n+1)) ∧
    ∃ u, Long u ∧ Uses [] u ∧ Matches group (original (n+1)) u ∧ Minimum [] group u ∧
      size u ≤ 6 ∧ Route 2 sameΓ u 6 2 := by
  have s : Matching.Callback.Symbols 2 [] := by
    rintro a j (h|⟨_,rfl,_⟩)
    · cases h
    · trivial
  have z : Uses [] short := by
    simp only [short,eta,Uses,and_self]
  obtain ⟨u,l,g,e,p⟩ := minimum group brief.1 z
  have w : size u ≤ 6 := p _ brief.1 z (fun r h => (e r h).symm)
  have m := together (solves n) brief.2.2
  exact ⟨ordered,(long_original _).1,(long_original _).2,solves n,u,l,g,
    fun r h => (m r h).trans (e r h),p,w,(linear s u twin_range g).1 l trivial sameΓ
    (Nat.zero_le _) w⟩

end Matching.Visit
