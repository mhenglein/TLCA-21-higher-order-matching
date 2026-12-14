import TraceCutColours

/-! An attained lower bound for each parameter separately suffices
for the common first-visit condition. -/
namespace Matching.TraceCut

open Cellular (Le monotone)

variable {Γ : Ctx} {i : Nat} {ps : List (Trial Γ)}

def Least (i : Nat) (ps : List (Trial Γ)) :=
  ∀ {a} (x : Var Γ a), ∃ p ∈ ps, ∀ q ∈ ps, Le i a (p.light x).val (q.light x).val

theorem transfer {a : Ty} (x : Var Γ a) (p q : Trial Γ)
    (h : Le i a (p.light x).val (q.light x).val)
    {b : Bool} {g : Gate [a] i} (u : Takes g (singleTrial p x) b) :
    Takes g (singleTrial q x) b := by
  refine monotone g (lamp (singleTrial p x) i b) (lamp (singleTrial q x) i b) ?_ rfl u
  intro c j
  cases j with
  | vz => exact fun _ r => r
  | vs j =>
    cases j with
    | vz => exact fun _ r => r
    | vs j =>
      cases j with
      | vz => exact h
      | vs j => cases j

theorem below (l : Least i ps) : Ordered i ps := by
  apply ordered
  apply factor.mpr
  rintro a x g m h ⟨⟨p,r,b⟩,⟨q,s,c⟩⟩
  obtain ⟨t,j,z⟩ := l x
  have e := h t j
  cases u : m t with
  | true =>
    rw [u] at e
    have y := h _ s
    rw [c] at y
    exact clash true (transfer x _ _ (z _ s) e) y
  | false =>
    rw [u] at e
    have y := h _ r
    rw [b] at y
    exact clash false (transfer x _ _ (z _ r) e) y

end Matching.TraceCut
