import TraceCutBound
import Probes

/-! Open the leading parameters of a component. A full
syntactic probe then gives an ordinary static trial. -/
namespace Matching.TraceCut

open Positive (Args Probe fill ask top)
open Ground (higher)

variable {Γ Δ : Ctx} {a : Ty} {n : Nat}

def params : Ty → Ctx → Ctx
  | .atom _, Γ => Γ
  | .arr a b, Γ => params b (a :: Γ)

def wrap (Γ : Ctx) : (a : Ty) → Tm (params a Γ) (.atom a.result) → Tm Γ a
  | .atom _, t => t
  | .arr a b, t => .lam (wrap (a :: Γ) b t)

theorem opened (t : Tm Γ a) (h : Long t) :
    ∃ u : Tm (params a Γ) (.atom a.result), Long u ∧ wrap Γ a u = t := by
  induction a generalizing Γ with
  | atom => exact ⟨_,h,rfl⟩
  | arr _ _ _ ih =>
    cases h with
    | lam l =>
      obtain ⟨v,k,e⟩ := ih _ l
      exact ⟨_,k,congrArg Tm.lam e⟩

theorem count (a : Ty) (Γ : Ctx) : (higher Γ).length ≤ (higher (params a Γ)).length := by
  induction a generalizing Γ with
  | atom => exact Nat.le_refl _
  | arr a b _ ih =>
    exact Nat.le_trans (by rw [Ground.higher_cons]; exact Nat.le_add_right _ _) (ih (a :: Γ))

theorem wrapped (a : Ty) (Γ : Ctx) (t : Tm (params a Γ) (.atom a.result))
    (k : (higher (params a Γ)).length ≤ n) (h : Fits n t) : Fits n (wrap Γ a t) := by
  induction a generalizing Γ with
  | atom => exact h
  | arr a b _ ih =>
    have y := ih _ t k h
    exact ⟨.lam y.1,(Bool.and_eq_true _ _).mpr
      ⟨Cellular.within _ (Nat.le_trans (count (a ⇒ b) Γ) k),y.2⟩⟩

def supply : {a : Ty} → (s : Args Δ a) → {Γ : Ctx} → Sub Γ Δ → Sub (params a Γ) Δ
  | _, .stop, _, σ => σ
  | _, .more u s, _, σ => supply s (push u σ)

theorem through (s : Args Δ a) {t u : Tm Δ a} (h : Conv t u) :
    Conv (fill s t) (fill s u) := by
  induction s with
  | stop => exact h
  | more _ _ ih => exact ih (.app h (.refl _))

theorem applied (s : Args Δ a) (σ : Sub Γ Δ) (t : Tm (params a Γ) (.atom a.result)) :
    Conv (fill s (sub σ (wrap Γ a t))) (sub (supply s σ) t) := by
  induction s generalizing Γ with
  | stop => exact .refl _
  | @more a b u s ih =>
    let v := wrap (a :: Γ) b t
    have eq : sub (single u) (sub (slift σ) v) = sub (push u σ) v := by
      rw [sub_sub]
      congr 1
      funext _ x
      cases x with
      | vz => rfl
      | vs i =>
        rw [slift,sub_ren]
        exact sub_id _
    have beta := Conv.beta (sub (slift σ) v) u
    rw [eq] at beta
    exact (through s beta).trans (ih (push u σ) t)

def trial (p : Probe a) : Trial (params a []) := ⟨supply p.args empty⟩

theorem tested (p : Probe a) (t : Tm (params a []) (.atom a.result)) :
    Conv (ask p (wrap [] a t)) (sub (trial p).give t) := by
  have eq : @empty p.ctx = @Live.asSub [] p.ctx top := by funext _ x; cases x
  have q := applied p.args empty t
  have h : sub (@empty p.ctx) (wrap [] a t) = ren top (wrap [] a t) := by
    rw [eq,Live.as_ren]
  rw [h] at q
  exact q

end Matching.TraceCut
