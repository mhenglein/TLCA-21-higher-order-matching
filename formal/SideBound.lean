import SideRoute

namespace Matching.Side

open Visit (Valid Route Reserve band sameΓ)
open Ground (expense)
open Matching.Callback (blockFee)
open StretchOps (count step_count)

def limit (F : Frame) (M R z : Nat) := rankBound (price F M) (band F M) R z

variable {Γ : Ctx} {F : Frame} {M R z y i d : Nat} {A : Sig}
  {t : Tm Γ (.atom i)}

theorem price_mono (l : z ≤ y) : price F M z ≤ price F M y :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos _) l)

theorem band_mono (l : z ≤ y) : band F M z ≤ band F M y :=
  Nat.add_le_add (Nat.add_le_add_right l _)
    (Nat.mul_le_mul_right _ (Visit.cap_mono l))

theorem band_room (z : Nat) : z ≤ band F M z :=
  Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)

/-- Each restart of order r that would precede a higher one
spends an exception from its starting context. A restart at
higher order renews this budget at a larger context. -/
theorem enough (v : Valid F M A true t) (l : Least F A true t)
    (k : Scope A R Γ) (g : count Γ ≤ z) (m : 1 ≤ R) (p : limit F M R z ≤ d) :
    Route M sameΓ t d M := by
  obtain ⟨rs,h,w⟩ := follow_aux _ v k m rfl (Nat.lt_succ_self _)
  obtain ⟨s,q⟩ := begin_phase (d := d) h v l (h.route v l).1 g
  exact q (Nat.le_trans (s.length_le w price_mono band_mono band_room) p)

end Matching.Side
