import LoftName

namespace Matching.Loft

open Profile (Mask Keeps full enable left)
open SelectorUse (Family Env)
open Saturation (Form)
open Visit (size positive both_sizes)

variable {Γ Δ Ξ Ω : Ctx} {a b c : Ty} {d i k j n : Nat}

open Profile (Mask Labels change)
open Visit (Host Board)
variable {ρ : Ren Γ Δ} {σ : Sub Δ Ξ} {τ : Ren Γ Ξ}
  {v : Family Δ a}

theorem drop_ren (ρ : Ren Γ Δ) (d : Nat) (s : Slots i a k) :
    ren ρ (drop d Γ s) = drop d Δ s :=
  (sub_id _).symm.trans ((sub_ren _ ρ vars).trans (drop_sub _ _))

theorem Chain.board (s : @Chain Γ Δ (@ρ) j a v) (d : Nat) (p : Mask)
    {r : Labels Ω} {σ : Sub Ω Δ} {η : Ren Δ Ω}
    (h : Board ρ (s.list d) r σ η) :
    ∃ t, ∀ m, Conv (sub σ (change m r j t)) (s.second d p m) := by
  induction s generalizing Ω with
  | still t =>
    exact ⟨ren η t,fun m => by rw [h.untouched]; exact .refl _⟩
  | app l g ih ig =>
    obtain ⟨t,e⟩ := ih (h.mono (List.subset_append_left _ _))
    obtain ⟨u,y⟩ := ig (h.mono (List.subset_append_right _ _))
    exact ⟨.app t u,fun m => (e m).app (y m)⟩
  | lam s ih =>
    obtain ⟨t,e⟩ := ih (h.enter _)
    exact ⟨.lam t,fun m => .lam (e m)⟩
  | @test Δ a i k j ρ s g y =>
    by_cases w : p j = true
    · refine ⟨ren η (ren ρ y),?_⟩
      intro m
      rw [h.untouched]
      simp only [second,w,ite_true]
      exact .refl _
    · obtain ⟨x,z,u⟩ := h.listed ⟨i,k,host s (erase d y)⟩ List.mem_cons_self
      refine ⟨client d s (.var x),?_⟩
      intro m
      simp only [second,ite_eq_right w]
      refine Conv.trans (client_name s m r z j σ) ?_
      split
      · change σ x = ren ρ (host s (erase d y)) at u
        rw [u,proxy_ren]
        have e : ren ρ (host s (erase d y)) = host s (ren ρ (erase d y)) := by
          rw [← sub_id (ren ρ _),sub_ren,host_sub,← sub_ren,sub_id]
        rw [e]
        exact .refl _
      · rw [drop_ren]; exact .refl _

end Matching.Loft
