import LoftRetract

namespace Matching.Loft

open Exposure (normal correct)
open SelectorUse (hold)

variable {Γ Δ Ξ Ω : Ctx} {a b c : Ty} {d i k : Nat}

open Profile (Relay Callback)

def host (s : Slots i a k) (y : Tm Γ (a ⇒ .atom i)) : Tm Γ (Relay i k) :=
  .lam (.app (ren shift y) (raise s (.var .vz)))

def client (d : Nat) (s : Slots i a k) (r : Tm Γ (Relay i k)) : Tm Γ (a ⇒ .atom i) :=
  .lam (.app (ren shift r) (lower d s (.var .vz)))

def proxy (d : Nat) (s : Slots i a k) (y : Tm Γ (a ⇒ .atom i)) :=
  client d s (host s y)

theorem client_sub (σ : Sub Γ Δ) (s : Slots i a k) (r : Tm Γ (Relay i k)) :
    sub σ (client d s r) = client d s (sub σ r) := by
  rw [client,client,sub,sub,lower_sub,ren_sub,sub_ren]; rfl

theorem host_sub (σ : Sub Γ Δ) (s : Slots i a k) (y : Tm Γ (a ⇒ .atom i)) :
    sub σ (host s y) = host s (sub σ y) := by
  rw [host,host,sub,sub,raise_sub,ren_sub,sub_ren]; rfl

theorem proxy_ren (ρ : Ren Γ Δ) (s : Slots i a k) (y : Tm Γ (a ⇒ .atom i)) :
    ren ρ (proxy d s y) = proxy d s (ren ρ y) := by
  rw [← sub_id (ren ρ _),sub_ren,proxy,client_sub,host_sub,← sub_ren,sub_id]
  rfl

theorem client_app (s : Slots i a k) (r : Tm Γ (Relay i k)) (u : Tm Γ a) :
    Conv (.app (client d s r) u) (.app r (lower d s u)) := by
  refine (Conv.beta _ _).trans ?_
  erw [sub,sub_ren,sub_id,lower_sub]
  exact .refl _

theorem proxy_app (s : Slots i a k) (y : Tm Γ (a ⇒ .atom i)) (u : Tm Γ a) :
    Conv (.app (proxy d s y) u) (.app y (round d s u)) := by
  refine (client_app _ _ _).trans ((Conv.beta _ _).trans ?_)
  erw [sub,sub_ren,sub_id,raise_sub]
  exact .refl _

theorem proxy_below (s : Slots i a k) (y : Tm Γ (a ⇒ .atom i)) :
    Below d (a ⇒ .atom i) (proxy d s y) y := by
  intro Δ ρ u v h
  rw [proxy_ren]
  exact (Below.app (Below.self d (ren ρ y)) ((round_below _ _).trans h)).conv
    (proxy_app _ _ _).symm (.refl _)

theorem proxy_above (s : Slots i a k) (g : gate a = true) {y : Tm Γ (a ⇒ .atom i)}
    (w : Shade d _ y) : Below d _ y (proxy d s y) := by
  intro Δ ρ u v h
  rw [proxy_ren]
  intro p
  have m := round_trip s g (w := u) (fun r => w ρ _ r p)
  have j := ((Conv.refl (ren ρ y)).app m).trans (proxy_app _ _ _).symm
  exact j.trans (Below.app (Below.self d (proxy d s (ren ρ y))) h (p.conv j))

end Matching.Loft
