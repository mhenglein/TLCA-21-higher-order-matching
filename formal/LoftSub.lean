import LoftTested

namespace Matching.Loft

open Exposure (normal correct)
open SelectorUse (hold)

variable {Γ Δ Ξ Ω : Ctx} {a b c : Ty} {d i k : Nat}

open Star (U)

theorem sub_useOne (σ : Sub Γ Δ) (b : Ty) (p : Tm Γ (U b.result)) :
    sub σ (useOne d b p) = useOne d b (sub σ p) := by
  rw [useOne,useOne,sub,sub,sub_ren,ren_sub,drain_sub]; rfl

theorem sub_seeOne (σ : Sub Γ Δ) (b : Ty) (p : Tm Γ (b ⇒ .atom b.result)) :
    sub σ (seeOne b p) = seeOne b (sub σ p) := by
  rw [seeOne,seeOne,sub,sub,sub_ren,ren_sub,SelectorUse.sub_hold]; rfl

theorem lower_sub (σ : Sub Γ Δ) (s : Slots i a k) (v : Tm Γ a) :
    sub σ (lower d s v) = lower d s (sub σ v) := by
  induction s generalizing Γ Δ with
  | stop => rfl
  | leaf _ _ ih => rw [lower,lower,ih]; rfl
  | op b _ ih => erw [lower,lower,sub,ih,sub,sub_useOne,sub_ren,ren_sub]; rfl

theorem raise_sub (σ : Sub Γ Δ) (s : Slots i a k) (v : Tm Γ (Profile.Callback i k)) :
    sub σ (raise s v) = raise s (sub σ v) := by
  induction s generalizing Γ Δ with
  | stop => rfl
  | leaf _ _ ih => rw [raise,raise,sub,ih,sub_ren,ren_sub]; rfl
  | op b _ ih => erw [raise,raise,sub,ih,sub,sub_seeOne,sub_ren,ren_sub]; rfl

theorem lower_ren (ρ : Ren Γ Δ) (s : Slots i a k) (v : Tm Γ a) :
    ren ρ (lower d s v) = lower d s (ren ρ v) := by
  have h (t : Tm Γ a) : sub (fun i => .var (ρ i)) t = ren ρ t :=
    (sub_ren _ ρ vars).symm.trans (sub_id _)
  exact (sub_id _).symm.trans ((sub_ren _ ρ _).trans
    ((lower_sub _ _ _).trans (congrArg _ (h _))))

theorem lower_conv (s : Slots i a k) {v w : Tm Γ a} (e : Conv v w) :
    Conv (lower d s v) (lower d s w) := by
  induction s generalizing Γ with
  | stop => exact e
  | leaf _ _ ih => exact ih (e.app (.refl _))
  | op _ _ ih => exact .lam (ih ((e.rename shift).app (.refl _)))

theorem raise_conv (s : Slots i a k) {v w : Tm Γ (Profile.Callback i k)} (e : Conv v w) :
    Conv (raise s v) (raise s w) := by
  induction s generalizing Γ with
  | stop => exact e
  | leaf _ _ ih => exact .lam (ih (e.rename shift))
  | op _ _ ih => exact .lam (ih ((e.rename shift).app (.refl _)))

end Matching.Loft
