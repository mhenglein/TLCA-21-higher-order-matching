import VisitDepth

namespace Matching.Visit

open Profile
open Saturation (Form)

open TraceCut (Trial)
open Matching.Callback (Matches)

variable {Γ : Ctx} {A : Sig} {i : Nat} {ps : List (Trial Γ)}
  {t : Tm Γ (.atom i)} {ss : List (Host Γ)}

/-- The fixed parts of the marked calls must come from Γ.
There is no restriction on the calls between marks. -/
theorem shorten (l : Long t) (g : Uses A t) (h : Along A Γ sameΓ t ss)
    (w : 2 * cost ps t < ss.length + ps.length) :
    ∃ v, Long v ∧ Uses A v ∧ Matches ps t v ∧ size v < size t := by
  obtain ⟨_,_,_,_,_,p⟩ := packet h l g
  obtain ⟨L,b,m⟩ := p.all ps
  obtain ⟨v,e,a,j,_,k⟩ := p.save L
  refine ⟨_,a,j,fun r y => (m (enable L) (fun _ h => decide_eq_true h) _ y).trans
    (e.subst r.give),?_⟩
  apply Nat.lt_of_not_ge
  intro z
  have f := Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (k z))
    (show left L 0 ≤ L.length from List.length_filter_le _ _)
  omega

theorem Minimum.tree (p : Minimum A ps t) (l : Long t) (g : Uses A t)
    (h : Along A Γ sameΓ t ss) : ss.length + ps.length ≤ 2 * cost ps t := by
  apply Nat.le_of_not_gt
  intro w
  obtain ⟨_,a,b,y,c⟩ := shorten l g h w
  exact Nat.not_lt_of_le (p _ a b y) c

theorem minimum (ps : List (Trial Γ)) (l : Long t) (g : Uses A t) :
    ∃ v, Long v ∧ Uses A v ∧ Matches ps t v ∧ Minimum A ps v := by
  let ok (u : Tm Γ (.atom i)) := Long u ∧ Uses A u ∧ Matches ps t u
  obtain ⟨u,⟨a,b,m⟩,p⟩ := CompleteHead.least size (ok := ok) ⟨t,l,g,fun _ _ => .refl _⟩
  exact ⟨_,a,b,m,fun w j k v => p w ⟨j,k,fun r y => (m r y).trans (v r y)⟩⟩

end Matching.Visit
