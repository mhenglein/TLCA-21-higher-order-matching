import LoftPlug

namespace Matching.Loft

open Profile (Mask Keeps full enable left)
open SelectorUse (Family Env)
open Saturation (Form)
open Visit (size positive both_sizes)

/-- A family of terms with occurrences of fixed operators
marked at their argument depths. Bound names are untouched. -/
inductive Chain (Γ : Ctx) :
    {Δ : Ctx} → Ren Γ Δ → Nat → {a : Ty} → Family Δ a → Type
  | still {Δ a j} {ρ : Ren Γ Δ} (t : Tm Δ a) : Chain Γ ρ j (fun _ => t)
  | app {Δ a b j} {ρ : Ren Γ Δ} {f : Family Δ (a ⇒ b)} {x : Family Δ a} :
      Chain Γ ρ j f → Chain Γ ρ (j+1) x → Chain Γ ρ j (fun m => .app (f m) (x m))
  | lam {Δ a b j} {ρ : Ren Γ Δ} {t : Family (a :: Δ) b} :
      Chain Γ (fun x => .vs (ρ x)) j t → Chain Γ ρ j (fun m => .lam (t m))
  | test {Δ a i k j} {ρ : Ren Γ Δ} (s : Slots i a k) (g : gate a = true)
      (v : Tm Γ (a ⇒ .atom i)) :
      Chain Γ ρ j (fun m => if m j then ren ρ v else drop 0 Δ s)

variable {Γ Δ Ξ Ω : Ctx} {a b c : Ty} {d i k j n : Nat}

def Extends (ρ : Ren Γ Δ) (σ : Sub Δ Ω) (τ : Ren Ξ Ω) (e : Sub Γ Ξ) :=
  ∀ {a} (x : Var Γ a), σ (ρ x) = ren τ (e x)

variable {ρ : Ren Γ Δ} {σ : Sub Δ Ω} {τ : Ren Ξ Ω} {e : Sub Γ Ξ}
  {v : Family Δ a}

theorem Extends.term (p : Extends ρ σ τ e) (t : Tm Γ a) :
    sub σ (ren ρ t) = ren τ (sub e t) := by
  rw [sub_ren,ren_sub]
  exact congrArg (fun x : Sub Γ Ω => sub x t) (funext fun _ => funext fun j => p j)

theorem Extends.under (p : Extends ρ σ τ e) (b : Ty) :
    Extends (fun x => .vs (b := b) (ρ x)) (slift σ)
      (fun x => .vs (b := b) (τ x)) e := by
  intro _ j
  change ren shift (σ (ρ j)) = _
  exact (congrArg (ren shift) (p j)).trans (ren_ren _ _ _)

theorem Chain.specialize (s : @Chain Γ Δ (@ρ) j a v) (p : Extends ρ σ τ e) :
    Nonempty (Chain Ξ τ j (fun m => sub σ (v m))) := by
  induction s generalizing Ω with
  | still t => exact ⟨.still _⟩
  | app _ _ l r =>
    obtain ⟨h⟩ := l p
    obtain ⟨k⟩ := r p
    exact ⟨.app h k⟩
  | lam _ ih =>
    obtain ⟨h⟩ := ih (p.under _)
    exact ⟨.lam h⟩
  | @test _ _ _ _ _ ρ s g v =>
    simp only [apply_ite (fun t => sub σ t),p.term,drop_sub]
    exact ⟨.test s g (sub e v)⟩

end Matching.Loft
