import LoftAligned

namespace Matching.Loft

open Exposure (normal correct)
open SelectorUse (hold)

variable {Γ Δ Ξ Ω : Ctx} {a b c : Ty} {d i k : Nat}

theorem Aligned.use {f : Tm Δ (a ⇒ b)} {g h : Tm Ξ (a ⇒ b)}
    {t : Tm Δ a} {x y : Tm Ξ a} (p : Aligned d f g h) (k : Tested d t x y) :
    Aligned d (.app f t) (.app g x) (.app h y) := by
  cases p with
  | rigid m l e =>
    exact .rigid (m.app (correct t).1) (.app l (correct t).2)
      (fun q => (e (fun c z => q c (List.mem_append_left _ z))).app
        (k.1 (fun c z => q c (List.mem_append_right _ z))))
  | op r q l =>
    apply Aligned.answer
    intro w
    have u := l (fun j => j) x y (k.2 r (fun v => Shade.app q v w))
    rwa [ren_id,ren_id] at u

variable {z : Sub Γ Δ} {e f : Sub Γ Ξ} {t : Tm (a :: Γ) b}

theorem Tests.under (p : Tests d z e f) :
    Tests d (slift (b := a) z) (slift e) (slift f) := by
  intro c j
  cases j with
  | vz => exact .rigid (.refl _) (.var _) (fun _ => .refl _)
  | vs j => exact (p j).rename shift shift

theorem Tests.move {Ω : Ctx} (p : Tests d z e f) (ρ : Ren Δ Ω)
    {x : Tm Ω a} {y : Tm (a :: Ξ) a} (h : Aligned d x (.var .vz) y) :
    Tests d (push x (fun j => ren ρ (z j))) (slift e)
      (push y (fun j => ren shift (f j))) := by
  intro c j
  cases j with
  | vz => exact h
  | vs j => exact (p j).rename ρ shift

theorem first_lam (p : Tests d z e f)
    (h : ∀ {Δ Ξ : Ctx} {z : Sub (a :: Γ) Δ} {e f : Sub (a :: Γ) Ξ}, Tests d z e f →
      Tested d (sub z t) (sub e t) (sub f t))
    (r : (a ⇒ b).order ≤ 2) (w : ¬ Shade d (a ⇒ b) (sub z (.lam t))) :
    Conv (sub e (.lam t)) (hold _ (a ⇒ b) (drain d (sub f (.lam t)))) := by
  obtain ⟨u,v⟩ := Nat.max_le.mp r
  obtain ⟨i,rfl⟩ := SelectorUse.low (Nat.le_of_succ_le_succ u)
  obtain ⟨_,ρ,x,g,k⟩ := enter w
  have m := h (p.move ρ (y := blank d _ (.atom i)) (.answer (fun r => False.elim (g r))))
  refine Conv.lam ((m.2 v k).trans (hold_conv b ?_))
  simp only [drain,drain_ren,ren,blank_ren]
  exact drain_conv (app_sub t f shift _).symm

end Matching.Loft
