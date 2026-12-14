import LoftAlong

namespace Matching.Loft

open Profile (Mask Keeps full enable left)
open SelectorUse (Family Env)
open Saturation (Form)
open Visit (size positive both_sizes)

variable {Γ Δ Ξ Ω : Ctx} {a b c : Ty} {d i k j n : Nat}

open Visit (sameΓ cost Minimum)
open TraceCut (Trial)

variable {t : Tm Γ (.atom i)} {A : Sig} {ps : List (Trial Γ)}

/-- Keep enough layers on a single path to answer every trial. An
unprotected selected call saves at least one head, even if a later
selected site lies inside an argument that disappears altogether. -/
theorem replace (m : Along Γ sameΓ t n) (l : Long t) (g : Uses A t)
    (ps : List (Trial Γ)) :
    ∃ w, Long w ∧ Uses A w ∧ Matching.Callback.Matches ps t w ∧
      size w + n + ps.length ≤ size t + 3 * cost ps t := by
  obtain ⟨v,h⟩ := m.plan (q := true) l g 0
  obtain ⟨c⟩ := h.chain
  obtain ⟨L,b,y⟩ := c.group ps
  rw [h.original] at b y
  obtain ⟨w,e,p,u,z⟩ := h.save L
  have k := y (enable L) (fun _ r => decide_eq_true r)
  have a : left L 0 ≤ L.length := List.length_filter_le _ _
  exact ⟨w,p,u,fun r j => (k r j).trans (e.subst r.give),by omega⟩

theorem bound (k : Minimum A ps t) (l : Long t) (g : Uses A t) (m : Along Γ sameΓ t n) :
    n + ps.length ≤ 3 * cost ps t := by
  obtain ⟨w,p,u,h,q⟩ := replace m l g ps
  have := k _ p u h
  omega

theorem cap : Cap := fun p l g h =>
  Nat.le_trans (Nat.le_add_right _ _) (bound p l g h)

end Matching.Loft
