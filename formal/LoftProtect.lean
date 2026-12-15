import LoftPasses

namespace Matching.Loft

open Profile (Mask Keeps full enable left)
open SelectorUse (Family Env)
open Saturation (Form)
open Visit (size positive both_sizes)

variable {Γ Δ Ξ Ω : Ctx} {a b c : Ty} {d i k j n : Nat}

variable {ρ : Ren Γ Δ} {σ : Sub Δ Ξ} {τ : Ren Γ Ξ}
  {v : Family Δ a}

theorem Protected.sub (t : Tm Δ a) (e : Env Δ Ξ)
    (p : ∀ {b} (x : Var Δ b), Protected b (fun m => e m x)) :
    Protected a (fun m => Matching.sub (e m) t) := by
  have h := assign (fun _ i => .con i) (fun _ => true) 0 (fun _ _ => rfl) t e p
  simp only [ite_true] at h
  exact h

theorem Chain.protect (s : @Chain Γ Δ (@ρ) j a v) (d : Nat)
    (e : Env Δ Ξ) (q : ∀ m, Held ρ (e m) τ)
    (p : ∀ {b} (x : Var Δ b), Protected b (fun m => e m x)) :
    Protected a (fun m => sub (e m) (s.first d m)) := by
  induction s generalizing Ξ with
  | still u => exact Protected.sub u e p
  | app _ _ l r => exact Protected.app (l e q p) (r e q p)
  | lam t ih =>
    apply Protected.lam
    intro Ω υ x h
    simp only [under_lam]
    apply ih (τ := fun x => υ (τ x)) _ (fun m => Held.more (@q m) υ (x m))
    intro b u
    cases u with
    | vz => exact h
    | vs j => exact (p j).rename υ
  | @test _ a i _ j ρ s _ y =>
    exact Protected.change (a := a ⇒ .atom i) (w := fun m => sub (e m) (ren ρ (if m j then y else erase d y)))
      (Protected.rename (a := a ⇒ .atom i) (erasures y d j) τ)
      (fun m => by rw [Held.term (@q m)]; exact .refl _)

theorem Chain.erased (s : @Chain Γ Δ (@ρ) j a v) (d : Nat) :
    ∃ L, L.length ≤ Visibility.heads (nf (v full)) ∧
      ∀ m, Keeps m L → Conv (v full) (s.first d m) := by
  obtain ⟨t,L,g,w,h⟩ := Protected.read (s.protect (τ := ρ) d (fun _ => vars)
    (fun _ {_} _ => rfl) (fun _ => Protected.always _))
  simp only [sub_id] at h
  have k := h full (SelectorUse.all_on _)
  rw [s.start] at k
  refine ⟨L,?_,fun m p => k.trans (h m p).symm⟩
  rw [k.same_nf,(Tally.long_code _).1 g]
  exact w

end Matching.Loft
