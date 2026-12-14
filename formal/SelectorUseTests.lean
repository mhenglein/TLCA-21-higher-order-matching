import SelectorUseWhole

namespace Matching.SelectorUse

open Profile (Mask Keeps full)
open Visit (size positive both_sizes)

open TraceCut (Trial)
open Visit (cost Minimum)
open Profile (enable left)
open Matching.Callback (Matches)

variable {Γ : Ctx} {i : Nat} {A : Sig} {d n : Nat} {r : Track Γ (.atom i)}
  {t : Tm Γ (.atom i)} {v : Family Γ (.atom i)} {ps : List (Trial Γ)}

theorem Plan.many (p : Plan A clear d n true r t v) (ps : List (Trial Γ)) :
    ∃ L, L.length + ps.length ≤ cost ps t ∧ ∀ m, Keeps m L → Matches ps t (v m) := by
  induction ps with
  | nil => exact ⟨[],Nat.le_refl _,by intro _ _ _ w; cases w⟩
  | cons q ps ih =>
    obtain ⟨L,b,w⟩ := ih
    obtain ⟨U,c,j⟩ := (p.safe q.give).support
    rw [p.all] at c j
    refine ⟨U ++ L,?_,?_⟩
    · simp only [cost,List.map_cons,List.sum_cons,List.length_cons,List.length_append] at b ⊢
      omega
    · intro m k y z
      rcases List.mem_cons.mp z with rfl|z
      · exact j m (fun _ g => k _ (List.mem_append_left _ g))
      · exact w m (fun _ g => k _ (List.mem_append_right _ g)) y z

theorem replace (ps : List (Trial Γ)) (l : Long t) (g : Uses A t) :
    ∃ v, Long v ∧ Uses A v ∧ Matches ps t v ∧
      size v + count t + ps.length ≤ size t + cost ps t := by
  obtain ⟨u,p⟩ := tree (q := true) l g clear 0
  obtain ⟨L,b,w⟩ := p.many ps
  obtain ⟨v,e,z,h,q⟩ := p.simplify L
  have m := w (enable L) (fun _ i => decide_eq_true i)
  have a : left L 0 ≤ L.length := List.length_filter_le _ _
  exact ⟨v,z,h,fun r i => (m r i).trans (e.subst r.give),by unfold count; omega⟩

theorem bound (p : Minimum A ps t) (l : Long t) (g : Uses A t) :
    count t + ps.length ≤ cost ps t := by
  obtain ⟨v,e,z,m,b⟩ := replace ps l g
  have := p v e z m
  omega

end Matching.SelectorUse
