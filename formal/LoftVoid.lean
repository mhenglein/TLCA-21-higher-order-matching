import LoftTerm
import LoftErase

namespace Matching.Loft

open Exposure (normal correct)
open SelectorUse (hold)

variable {Γ Δ Ξ Ω : Ctx} {a b c : Ty} {d i k : Nat}

theorem erase_facts (t : Tm Γ a) (d : Nat) :
    Shade d a (erase d t) ∧ Below d a (erase d t) t := by
  let I : Relabel.Image := fun b _ => blank d [] b
  have shade (Δ : Ctx) (z : Sub Γ Δ) (h : ∀ {b} (x : Var Γ b), Shade d b (z x)) :
      Shade d a (sub z (Relabel.map I t)) := by
    induction t generalizing Δ with
    | var x => exact h x
    | con =>
      simp only [I,Relabel.map,blank_sub]
      exact shaded _ _ _
    | app _ _ l r => exact Shade.app (l _ z h) (r _ z h)
    | lam t ih =>
      apply Shade.lam
      intro Ξ ρ v g
      rw [under_lam]
      apply ih
      intro b j
      cases j with
      | vz => exact g
      | vs j => exact (h j).rename ρ
  have below (Δ : Ctx) (z w : Sub Γ Δ)
      (h : ∀ {b} (x : Var Γ b), Below d b (z x) (w x)) :
      Below d a (sub z (Relabel.map I t)) (sub w t) := by
    clear shade
    induction t generalizing Δ with
    | var x => exact h x
    | con =>
      simp only [I,Relabel.map,blank_sub]
      exact .blank _ _
    | app _ _ l r => exact Below.app (l _ z w h) (r _ z w h)
    | lam t ih =>
      apply Below.lam
      intro Ξ ρ v u g
      rw [under_lam,under_lam]
      apply ih
      intro b j
      cases j with
      | vz => exact g
      | vs j => exact (h j).rename ρ
  exact ⟨shade _ _ (fun j => shaded _ _ _),
    (below _ _ vars (fun j => .blank _ _)).conv (.refl _) (by rw [sub_id]; exact .refl _)⟩

theorem drain_conv {t u : Tm Γ a} (p : Conv t u) : Conv (drain d t) (drain d u) := by
  induction a with
  | atom => exact p
  | arr _ _ _ ih => exact ih (p.app (.refl _))

theorem drain_ren (ρ : Ren Γ Δ) (t : Tm Γ a) :
    ren ρ (drain d t) = drain d (ren ρ t) := by
  induction a with
  | atom => rfl
  | arr _ _ _ ih => simp only [drain]; erw [ih,ren,blank_ren]

theorem hold_ren (ρ : Ren Γ Δ) (a : Ty) (t : Tm Γ (.atom a.result)) :
    ren ρ (hold _ a t) = hold _ a (ren ρ t) := by
  induction a generalizing Γ Δ with
  | atom => rfl
  | arr _ _ _ ih => erw [hold,hold,ren,ih,ren_ren,ren_ren]; rfl

theorem hold_conv (a : Ty) {t u : Tm Γ (.atom a.result)} (p : Conv t u) :
    Conv (hold Γ a t) (hold Γ a u) := by
  induction a generalizing Γ with
  | atom => exact p
  | arr _ _ _ ih => exact .lam (ih (p.rename shift))

end Matching.Loft
