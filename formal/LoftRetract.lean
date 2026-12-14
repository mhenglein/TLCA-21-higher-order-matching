import LoftRoundTrip

namespace Matching.Loft

open Exposure (normal correct)
open SelectorUse (hold)

variable {Γ Δ Ξ Ω : Ctx} {a b c : Ty} {d i k : Nat}

theorem test_below (t : Tm Γ a) :
    Below d a (hold Γ a (drain d t)) t := by
  induction a generalizing Γ with
  | atom => exact .self _ _
  | arr a b _ ih =>
    intro Δ ρ u v _
    have z := ih (.app (ren ρ t) (blank d Δ a))
    have k : Below d b (.app (ren ρ t) (blank d Δ a)) (.app (ren ρ t) v) :=
      Below.app (Below.self d (ren ρ t)) (Below.blank d v)
    refine (z.trans k).conv ?_ (.refl _)
    rw [hold_ren,drain_ren]
    exact (SelectorUse.hold_app _ _).symm

theorem spin_below (x : Tm Γ (b ⇒ .atom b.result)) :
    Below d (b ⇒ .atom b.result) (spin d b x) x := by
  intro Δ ρ u v h
  have r := Below.app (Below.self d (ren ρ x)) ((test_below u).trans h)
  exact r.conv ((match_spin x ρ _ u (.refl _))) (.refl _)

theorem round_sub (σ : Sub Γ Δ) (s : Slots i a k) (t : Tm Γ a) :
    sub σ (round d s t) = round d s (sub σ t) := by
  rw [round,round,raise_sub,lower_sub]

theorem apply_lam (ρ : Ren Γ Δ) (t : Tm (a :: Γ) b) (u : Tm Δ a) :
    Conv (.app (ren ρ (.lam t)) u) (sub (push u (fun j => .var (ρ j))) t) := by
  have v := app_sub t vars ρ u
  rw [sub_id] at v
  exact v

theorem round_below (s : Slots i a k) (t : Tm Γ a) :
    Below d a (round d s t) t := by
  induction s generalizing Γ with
  | stop => exact Below.self d t
  | leaf j s ih =>
    intro Δ ρ u v _
    rw [round_leaf]
    have g := apply_lam ρ (round d s (.app (ren shift t) (.con d))) u
    rw [round_sub,sub,sub,sub_ren] at g
    have q : sub (fun j => .var (ρ j)) t = ren ρ t :=
      (sub_ren _ ρ vars).symm.trans (sub_id _)
    erw [q] at g
    exact ((ih _).trans (Below.app (Below.self d (ren ρ t)) (Below.blank d v))).conv g.symm (.refl _)
  | op b s ih =>
    intro Δ ρ u v e
    have g := ((round_op (d := d) s t).rename ρ).app (.refl u)
    refine Below.conv ?_ (g.trans (apply_lam ρ _ u)).symm (.refl _)
    rw [round_sub,sub,sub_ren,spin,sub_useOne,sub_seeOne]
    have q : sub (fun j => .var (ρ j)) t = ren ρ t :=
      (sub_ren _ ρ vars).symm.trans (sub_id _)
    erw [q]
    exact (ih _).trans (Below.app (Below.self d (ren ρ t)) (Below.trans (a := b ⇒ .atom b.result) (spin_below (d := d) u) e))

end Matching.Loft
