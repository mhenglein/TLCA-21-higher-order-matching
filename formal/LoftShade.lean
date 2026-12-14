import LoftClear

namespace Matching.Loft

open Exposure (normal correct)
open SelectorUse (hold)

variable {Γ Δ Ξ Ω : Ctx} {a b c : Ty} {d i k : Nat}

/-- Lift the presence of a blank through arrows. -/
def Shade (d : Nat) : (a : Ty) → {Γ : Ctx} → Tm Γ a → Prop
  | .atom _, _, t => ¬ Clear d t
  | a ⇒ b, Γ, f => ∀ {Δ : Ctx} (ρ : Ren Γ Δ) (x : Tm Δ a), Shade d a x →
      Shade d b (.app (ren ρ f) x)

variable {t u : Tm Γ a} {f : Tm Γ (a ⇒ b)}

theorem Shade.rename (p : Shade d a t) (ρ : Ren Γ Δ) : Shade d a (ren ρ t) := by
  cases a with
  | atom => exact fun z => p ((Clear.ren ρ).mp z)
  | arr =>
    intro _ τ x q
    rw [ren_ren]
    exact p _ x q

theorem Shade.app (p : Shade d (a ⇒ b) f) (q : Shade d a t) :
    Shade d b (.app f t) := by
  have e := p (fun x => x) _ q
  rwa [ren_id] at e

theorem Shade.conv (p : Shade d a t) (e : Conv t u) : Shade d a u := by
  induction a generalizing Γ with
  | atom => exact fun z => p (z.conv e.symm)
  | arr _ _ _ ih => exact fun ρ _ h => ih (p ρ _ h) ((e.rename ρ).app (.refl _))

theorem Shade.lam {x : Tm (a :: Γ) b}
    (h : ∀ {Δ : Ctx} (ρ : Ren Γ Δ) (u : Tm Δ a), Shade d a u →
      Shade d b (sub (single u) (ren (rlift ρ) x))) :
    Shade d (a ⇒ b) (.lam x) := by
  intro Δ ρ u r
  exact (h ρ u r).conv (Conv.beta _ _).symm

theorem blank_ren (ρ : Ren Γ Δ) (d : Nat) (a : Ty) :
    ren ρ (blank d Γ a) = blank d Δ a := by
  induction a generalizing Γ Δ with
  | atom => rfl
  | arr _ _ _ ih => rw [blank,ren,blank,ih]

theorem shaded (d : Nat) (Γ : Ctx) (a : Ty) : Shade d a (blank d Γ a) := by
  induction a generalizing Γ with
  | atom j =>
    intro w
    unfold Clear at w
    rw [blank,Exposure.fixed (.base (.con _)),symbols] at w
    exact w _ List.mem_cons_self
  | arr a b _ ih =>
    apply Shade.lam
    intro Δ ρ u _
    rw [blank_ren,blank_sub]
    exact ih _

theorem app_sub (x : Tm (a :: Γ) b) (z : Sub Γ Δ) (ρ : Ren Δ Ξ) (u : Tm Ξ a) :
    Conv (.app (ren ρ (sub z (.lam x))) u)
      (sub (push u (fun i => ren ρ (z i))) x) :=
  (Conv.beta _ _).trans (by rw [under_lam]; exact .refl _)

theorem enter {x : Tm (a :: Γ) b} {z : Sub Γ Δ}
    (h : ¬ Shade d (a ⇒ b) (sub z (.lam x))) :
    ∃ (Ξ : Ctx) (ρ : Ren Δ Ξ) (u : Tm Ξ a), Shade d a u ∧
      ¬ Shade d b (sub (push u (fun j => ren ρ (z j))) x) := by
  apply Classical.byContradiction
  intro g
  exact h (fun ρ u p => (Classical.byContradiction
    (fun e => g ⟨_,ρ,u,p,e⟩) : Shade d b _).conv (app_sub x z ρ u).symm)

end Matching.Loft
