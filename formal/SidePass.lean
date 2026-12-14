import SideGround

namespace Matching.Side

open Visit (Valid Route Reserve band sameΓ)
open Ground (expense)
open Matching.Callback (blockFee)
open StretchOps (count step_count)

variable {Γ : Ctx} {F : Frame} {M : Nat} {A : Sig} {a b : Ty}
  {t : Tm (a :: Γ) b} {rs : List Nat}

theorem Current.under (k : Current F M A t rs) :
    Current F M A (.lam t) rs := by
  intro Δ ρ z d c p q u w
  obtain ⟨e,g⟩ := Nat.max_le.mp q
  have j := Nat.le_of_succ_le_succ e
  change blockFee b + Ground.charge a + M ≤ c at u
  have y : Ground.charge a ≤ c := by omega
  obtain ⟨m,v⟩ := k _ _ z d _ (p.enter (Nat.le_succ_of_le j)) g (by omega) (w.enter y)
  exact ⟨m,fun l => .lam y (v l)⟩

theorem Pending.under (k : Pending F M t rs) : Pending F M (.lam t) rs := by
  intro Δ ρ z d c h w
  change blockFee b + Ground.charge a ≤ c at h
  change count Γ + (blockFee b + Ground.charge a) ≤ z at w
  obtain ⟨m,v⟩ := k Δ (fun j => .vs (ρ j)) z d (c - Ground.charge a) (by omega)
    (by rw [step_count]; omega)
  exact ⟨m,fun l => .lam (by omega) (v l)⟩

end Matching.Side
