import StretchThin

namespace Matching.StretchOps

open Callback (O D K H G Iter Vec Block feed raise closeBlock)
open Visibility
open Callback (Env Word gate gates host offer value value_sub value_ren value_injective
  selector selector_value feed_app value_offer names)

variable {Γ Δ : Ctx} {i m : Nat}

/-- A gate may itself come from a derived host. -/
def mask (t : Tm Γ (H i m)) (s : Word m) : Tm Γ (G i m) :=
  sub (push t empty) (selector .vz s)

theorem render (t : Tm Γ (H i m)) (s : Word m) (e : Env Γ) :
    gate (i := i) (value false e (mask t s)) = gates (host (value false e t)) s := by
  rw [mask,value_sub]
  exact selector_value (c := false) (fun j => value false e (push t empty j)) _ _

theorem lift_gate (t : Tm Γ (H i m)) (s : Word m) (ρ : Ren Γ Δ) (w : Vec m (Tm Δ (O i))) :
    Conv (feed (ren ρ (mask t s)) w) (feed (ren ρ t) (fun j => offer s j (w j))) := by
  apply value_injective (c := false)
  rw [feed_app,feed_app,value_ren,value_ren]
  let e : Env Γ := fun j => names false (ρ j)
  let z : Callback.Vector m := fun j => value false (names false) (w j)
  refine (congrFun (render t s e) z).trans ?_
  apply congrArg (host (i := i) (value false e t))
  exact funext (fun j => (value_offer _ s j (w j)).symm)

theorem Plug.masked {t : Tm Γ (H i m)} (p : Plug t) (s : Word m) : Plug (mask t s) := by
  intro Δ ρ n h
  apply partial_feed (a := O i) (b := O i)
  intro w v
  exact ((p ρ h).feed _ (fun j => Callback.fits_offer h s j _ (v j))).congr
    (lift_gate t s ρ w)

end Matching.StretchOps
