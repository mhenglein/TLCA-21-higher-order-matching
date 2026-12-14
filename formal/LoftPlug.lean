import LoftProxy

namespace Matching.Loft

open Exposure (normal correct)
open SelectorUse (hold)

variable {Γ Δ Ξ Ω : Ctx} {a b c : Ty} {d i k : Nat}

open Profile (Relay Callback plug defaultRelay)

theorem use_id (d : Nat) (Γ : Ctx) (b : Ty) :
    Conv (useOne d b (.lam (.var .vz) : Tm Γ (Star.U b.result))) (probe d Γ b) := by
  unfold useOne probe
  refine Conv.lam ?_
  exact Conv.beta (.var .vz) _

theorem plug_lower (s : Slots i a k) (t : Tm Γ a) :
    Conv (plug i k (lower d s t)) (run d s t) := by
  induction s with
  | stop => exact .refl _
  | leaf _ _ ih => exact ih _
  | op b s ih =>
    simp only [plug,lower,run]
    refine (Profile.plug_conv ((Conv.beta _ _).trans ?_)).trans (ih _)
    erw [lower_sub,sub,sub_ren,sub_id,sub_useOne]
    exact lower_conv s ((Conv.refl _).app (use_id _ _ _))

theorem while_off (d : Nat) (Γ : Ctx) (s : Slots i a k) :
    Conv (client d s (defaultRelay i k)) (drop d Γ s) := by
  refine (Conv.eta _).trans ?_
  have p : ren (shift : Ren Γ (a :: Γ)) (client d s (defaultRelay (Γ := Γ) i k)) =
      client d s (defaultRelay i k) := by
    rw [← sub_id (ren shift _),sub_ren,client_sub,Visit.substitute_default]
  rw [p]
  refine .lam ((client_app _ _ _).trans ?_)
  refine (Conv.beta _ _).trans ?_
  rw [Profile.plug_sub]
  exact plug_lower _ _

theorem below_drain {x y : Tm Γ a} (z : Below d a x y) :
    Below d (.atom a.result) (drain d x) (drain 0 y) := by
  induction a with
  | atom => exact z
  | arr b _ _ ir => exact ir (Below.app z (Below.blank d (blank 0 Γ b)))

theorem below_drop (d : Nat) (Γ : Ctx) (s : Slots i a k) :
    Below d (a ⇒ .atom i) (drop d Γ s) (drop 0 Γ s) := by
  have h {i a k} (s : Slots i a k) {Δ : Ctx} {t v : Tm Δ a} (p : Below d a t v) :
      Below d (.atom i) (run d s t) (run 0 s v) := by
    induction s generalizing Δ with
    | stop => exact p
    | leaf j _ ih => exact ih (Below.app p (Below.blank d (.con 0 : Tm _ (.atom j))))
    | op b _ ih =>
      apply ih
      apply Below.app p
      intro _ ρ u w z
      rw [probe,probe,ren,ren]
      refine Below.conv ?_ (Conv.beta _ _).symm (Conv.beta _ _).symm
      rw [drain_ren,drain_ren,drain_sub,drain_sub]
      change Below d (.atom b.result) (drain d u) (drain 0 w)
      exact below_drain z
  apply Below.lam
  intro Δ ρ u v p
  have e (u : Tm Δ a) (n : Nat) :
      sub (single u) (ren (rlift ρ) (run n s (.var .vz))) = run n s u := by
    rw [sub_ren,run_sub]; rfl
  rw [e,e]
  exact h s p

end Matching.Loft
