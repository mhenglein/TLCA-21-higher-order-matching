import LoftRelate

namespace Matching.Loft

open Profile (Mask Keeps full enable left)
open SelectorUse (Family Env)
open Saturation (Form)
open Visit (size positive both_sizes)

variable {Γ Δ Ξ Ω : Ctx} {a b c : Ty} {d i k j n : Nat}

variable {ρ : Ren Γ Δ} {σ : Sub Δ Ξ} {τ : Ren Γ Ξ}
  {v : Family Δ a}

theorem Chain.finish (s : @Chain Γ Δ (@ρ) j a v) (d : Nat) (p m : Mask)
    (q : ∀ n, p n = true → m n = true) : Covered d ρ (s.second d p m) (v m) := by
  induction s with
  | still => exact Covered.refl _ _ _
  | app _ _ l r => exact Covered.app l r
  | lam _ ih => exact Covered.lam ih
  | @test Δ a i _ j ρ s g y =>
    intro Ξ τ e f h k _
    simp only [second,Held.term h]
    split
    · next w =>
      rw [ite_eq_left (q j w),Held.term k]
      exact Below.self d (ren τ y)
    · split
      · next _ =>
        rw [Held.term k]
        intro _ r x z q
        have l : Below d (a ⇒ .atom i) (proxy d s (erase d y)) y :=
          Below.trans (a := a ⇒ .atom i) (proxy_below s _) (erase_facts y d).2
        exact Below.rename (a := a ⇒ .atom i) l τ r x z q
      · next _ =>
        rw [drop_sub]
        have r : ren τ (drop d Γ s) = drop d Ξ s :=
          (sub_id _).symm.trans ((sub_ren _ τ vars).trans (drop_sub _ _))
        rw [r]
        intro _ υ x z w
        exact below_drop d Ξ s υ x z w

theorem Chain.intermediate (s : @Chain Γ Δ (@ρ) j a v) (d : Nat)
    (e : Clear d (v full)) :
    ∃ L, L.length ≤ Visibility.heads (nf (v full)) ∧
      Conv (v full) (s.second d (enable L) full) := by
  obtain ⟨L,k,h⟩ := s.erased d
  have c := h (enable L) (fun _ z => decide_eq_true z)
  exact ⟨L,k,c.trans (Covered.out (ρ := ρ) (s.begin d _) (e.conv c))⟩

end Matching.Loft
