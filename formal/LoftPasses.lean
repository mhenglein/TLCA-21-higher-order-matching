import LoftChain

namespace Matching.Loft

open Profile (Mask Keeps full enable left)
open SelectorUse (Family Env)
open Saturation (Form)
open Visit (size positive both_sizes)

variable {Γ Δ Ξ Ω : Ctx} {a b c : Ty} {d i k j n : Nat}

/-- Erase the supplied heads on the disabled layers. -/
def Chain.first (d : Nat) : {Δ : Ctx} → {ρ : Ren Γ Δ} → {j : Nat} → {a : Ty} →
    {v : Family Δ a} → @Chain Γ Δ (@ρ) j a v → Family Δ a
  | _, _, _, _, _, .still t, _ => t
  | _, _, _, _, _, .app l r, m => .app (l.first d m) (r.first d m)
  | _, _, _, _, _, .lam s, m => .lam (s.first d m)
  | _, ρ, j, _, _, .test _ _ y, m => ren ρ (if m j then y else erase d y)

/-- In a second pass, use a unary relay at the erased calls.
An unprotected relay supplies the default operations. -/
def Chain.second (d : Nat) (p : Mask) : {Δ : Ctx} → {ρ : Ren Γ Δ} → {j : Nat} →
    {a : Ty} → {v : Family Δ a} → @Chain Γ Δ (@ρ) j a v → Family Δ a
  | _, _, _, _, _, .still t, _ => t
  | _, _, _, _, _, .app l r, m => .app (l.second d p m) (r.second d p m)
  | _, _, _, _, _, .lam s, m => .lam (s.second d p m)
  | _, ρ, j, _, _, .test s _ y, m =>
    ren ρ (if p j then y else if m j then proxy d s (erase d y) else drop d Γ s)

def Chain.list (d : Nat) : {Δ : Ctx} → {ρ : Ren Γ Δ} → {j : Nat} → {a : Ty} →
    {v : Family Δ a} → @Chain Γ Δ (@ρ) j a v → List (Visit.Host Γ)
  | _, _, _, _, _, .still _ => []
  | _, _, _, _, _, .app l r => l.list d ++ r.list d
  | _, _, _, _, _, .lam s => s.list d
  | _, _, _, _, _, .test s _ y => [⟨_,_,host s (erase d y)⟩]

variable {ρ : Ren Γ Δ} {σ : Sub Δ Ξ} {τ : Ren Γ Ξ}
  {v : Family Δ a}

theorem Chain.start (s : @Chain Γ Δ (@ρ) j a v) : s.first d full = v full := by
  induction s with
  | still | test => rfl
  | lam t ih => exact congrArg Tm.lam ih
  | app l r e f => exact congr (congrArg Tm.app e) f

def Held (ρ : Ren Γ Δ) (σ : Sub Δ Ξ) (τ : Ren Γ Ξ) :=
  ∀ {b} (x : Var Γ b), σ (ρ x) = Tm.var (τ x)

theorem Held.term (p : Held ρ σ τ) (t : Tm Γ a) :
    sub σ (ren ρ t) = ren τ t := by
  have e : Extends ρ σ τ vars := fun j => p j
  rw [e.term,sub_id]

theorem Held.more (p : Held ρ σ τ) (υ : Ren Ξ Ω) (x : Tm Ω a) :
    Held (fun j => .vs (ρ j)) (push x (fun j => ren υ (σ j))) (fun j => υ (τ j)) := by
  intro b j
  exact congrArg (ren υ) (p j)

end Matching.Loft
