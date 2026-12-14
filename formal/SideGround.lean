import SidePhase

namespace Matching.Side

open Visit (Valid Route Reserve band sameΓ)
open Ground (expense)
open Matching.Callback (blockFee)
open StretchOps (count step_count)

variable {Γ : Ctx} {F : Frame} {M i z d : Nat} {A : Sig}
  {t : Tm Γ (.atom i)} {rs : List Nat}

theorem begin_phase (p : Path M t rs) (v : Valid F M A true t)
    (l : Least F A true t) (k : Current F M A t rs) (g : count Γ ≤ z) :
    Plan F M z rs ∧ (rs.length ≤ d → Route M sameΓ t d M) := by
  obtain ⟨b,e⟩ := k _ sameΓ _ d M (Old.start _) (Nat.le_add_right 1 2)
    (Nat.le_of_eq (Nat.zero_add M)) (v.reserve g)
  refine ⟨?_,e⟩
  cases rs with
  | nil => exact .nil
  | cons a rs => exact .cons (p.local_bound v l g) b

theorem finish (p : Path M t rs) (v : Valid F M A true t)
    (l : Least F A true t) (k : Current F M A t rs) :
    Current F M A t rs ∧ Pending F M t rs := by
  refine ⟨k,?_⟩
  intro Δ ρ z d c _ g
  have a : count Γ ≤ z := g
  obtain ⟨b,e⟩ := begin_phase (d := d-1) p v l k a
  refine ⟨b,?_⟩
  intro h
  cases d with
  | zero => omega
  | succ d => exact .restart (e (Nat.le_of_succ_le_succ h))

end Matching.Side
