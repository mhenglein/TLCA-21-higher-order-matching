import SideCarry

namespace Matching.Side

open Ground (expense)
open Visit (size positive both_sizes Valid Route Reserve)
open Matching.Callback (Batch blockFee)
open Positive (Args fill)
open Visit (move run)
open Profile (Callback)

/-- Every variable of order above three in the current context
already has a name in the context of the last restart. -/
def Old (ρ : Ren Δ Γ) := ∀ {a} (j : Var Γ a), 3 < a.order → ∃ i, ρ i = j

variable {Γ Δ : Ctx} {ρ : Ren Δ Γ} {a b : Ty} {f : Tm Γ (a ⇒ b)}
  {t : Tm Γ b} {x : Tm Γ a}

theorem Old.start (Γ : Ctx) : Old (Visit.sameΓ (Γ := Γ)) := fun j _ => ⟨j,rfl⟩

theorem Old.enter (h : Old ρ) (l : a.order ≤ 3) :
    Old (fun j => Var.vs (b := a) (ρ j)) := by
  intro b j k
  cases j with
  | vz => exact False.elim (Nat.not_lt_of_le l k)
  | vs j =>
    obtain ⟨i,w⟩ := h j k
    exact ⟨i,congrArg Var.vs w⟩

theorem unchanged (u : patch (.app f x) = .app f x) :
    patch f = f ∧ (a.result ≠ b.result → x = spare Γ a) := by
  rw [patch_app] at u
  obtain ⟨_,p⟩ := Tm.app.inj u
  refine ⟨?_,fun v => ?_⟩
  · exact eq_of_heq p.1
  · have k := p.2
    rw [ite_eq_right v] at k
    exact eq_of_heq k.symm

theorem lifted (h : Old ρ) (l : Head t) (p : 3 < (initial t).order) (w : patch t = t)
    (z : number (initial t) ≤ number b) : ∃ g : Tm Δ b, ren ρ g = t := by
  induction t with
  | var j =>
    obtain ⟨i,e⟩ := h j p
    exact ⟨.var i,congrArg Tm.var e⟩
  | con j => exact ⟨.con j,rfl⟩
  | lam => cases l
  | @app Γ a b f x ih _ =>
    change number (initial f) ≤ number b at z
    have m := (remaining f).2.1
    rw [number] at m
    have d : a.result ≠ b.result := by
      intro e
      rw [ite_eq_left e] at m
      omega
    rw [ite_eq_right d,Nat.add_zero] at m
    obtain ⟨k,y⟩ := unchanged w
    obtain ⟨g,e⟩ := ih h (Visit.parts (q := false) l).1 p k (by rw [number]; omega)
    exact ⟨.app g (spare _ _),by rw [ren,ren_spare,e,y d]⟩

end Matching.Side
