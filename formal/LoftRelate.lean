import LoftProtect

namespace Matching.Loft

open Profile (Mask Keeps full enable left)
open SelectorUse (Family Env)
open Saturation (Form)
open Visit (size positive both_sizes)

variable {Γ Δ Ξ Ω : Ctx} {a b c : Ty} {d i k j n : Nat}

def Covered (d : Nat) (ρ : Ren Γ Δ) (t u : Tm Δ a) :=
  ∀ {Ξ : Ctx} (τ : Ren Γ Ξ) (e f : Sub Δ Ξ), Held ρ e τ → Held ρ f τ →
    (∀ {b : Ty} (x : Var Δ b), Below d b (e x) (f x)) → Below d a (sub e t) (sub f u)

variable {ρ : Ren Γ Δ} {σ : Sub Δ Ξ} {τ : Ren Γ Ξ}
  {v : Family Δ a}

theorem Covered.refl (d : Nat) (ρ : Ren Γ Δ) (t : Tm Δ a) :
    Covered d ρ t t := fun _ _ _ _ _ h => Below.term _ _ _ h

theorem Covered.app {f g : Tm Δ (a ⇒ b)} {x y : Tm Δ a} (l : Covered d ρ f g)
    (r : Covered d ρ x y) : Covered d ρ (.app f x) (.app g y) :=
  fun τ _ _ e w p => Below.app (l τ _ _ e w p) (r τ _ _ e w p)

theorem Covered.lam {x y : Tm (a :: Δ) b}
    (h : Covered d (fun j => .vs (ρ j)) x y) :
    Covered d ρ (.lam x) (.lam y) := by
  intro Ξ τ e f l r p
  apply Below.lam
  intro Ω υ u v w
  rw [under_lam,under_lam]
  apply h _ _ _ (Held.more l υ u) (Held.more r υ v)
  intro _ j
  cases j with
  | vz => exact w
  | vs j => exact (p j).rename υ

theorem Covered.out {x y : Tm Δ a} (h : Covered d ρ x y) (q : Clear d x) :
    Conv x y := by
  have p : Held ρ vars ρ := fun _ => rfl
  have k := h ρ _ _ p p (fun j => .var d j)
  rw [sub_id,sub_id] at k
  exact k.read q

theorem Chain.begin (s : @Chain Γ Δ (@ρ) j a v) (d : Nat) (p : Mask) :
    Covered d ρ (s.first d p) (s.second d p full) := by
  induction s with
  | still => exact Covered.refl _ _ _
  | app _ _ l r => exact Covered.app l r
  | lam _ ih => exact Covered.lam ih
  | @test _ a i _ j ρ s g y =>
    intro Ξ τ e f h k _
    simp only [first,second,full,ite_true,Held.term h,Held.term k]
    have b : Below d (a ⇒ .atom i) (if p j then y else erase d y)
        (if p j then y else proxy d s (erase d y)) := by
      split
      · exact Below.self d y
      · exact proxy_above s g (erase_facts y d).1
    intro _ r x z q
    exact Below.rename (a := a ⇒ .atom i) b τ r x z q

end Matching.Loft
