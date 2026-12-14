import SelectorUseMove

namespace Matching.SelectorUse

open Profile (Mask Keeps full)
open Visit (size positive both_sizes)

variable {Γ Δ : Ctx} {a : Ty} {s : Seen Γ} {e : Env Γ Δ}

/-- Charge the support of the template only once, at the first
call. When it is a projection only that argument needs a bound. -/
theorem start (x : Var Γ a) (o : a.order ≤ 2) (p : Ready s e) :
    Flow s e (.start x id) (fun m => e m x) := by
  obtain ⟨t,L,l,b,w⟩ := (p.all x).read
  rcases Nat.lt_or_ge (size t) 2 with h|h
  · have z := positive t
    have u : ∀ m, Conv (e m x) t := by
      have a : L = [] := List.length_eq_zero_iff.mp (by omega)
      subst L
      exact fun m => w m (by intro j g; cases g)
    rcases leaf l (by omega) with ⟨y,rfl⟩|⟨j,rfl⟩|⟨k,rfl⟩
    · exact .constant _ (safe_var y) u
    · exact .constant _ (safe_con _ _ j) u
    · exact .select k u u
  · exact .paid L (freeze e x t) (fun _ => t)
      (fun _ => p.frozen o l h) (fun m g => freeze_ok (w m g))
      ((fixed o l).drop b) w

def Checked (s : Seen Γ) (r : Track Γ a) (t : Family Γ a) :=
  ∀ {Δ} (e : Env Γ Δ), Ready s e → Flow s e r (given e t)

theorem Checked.base {i : Nat} {r : Track Γ (.atom i)} {t : Family Γ (.atom i)}
    (h : Checked s r t) : Fits s t := fun f v => (h f v).base

theorem Fits.lam {b : Ty} {t : Family (a :: Γ) b} (p : Fits (lift s) t) :
    Fits s (fun m => .lam (t m)) := by
  intro Δ f g
  apply Safe.lam
  intro Ξ ρ v y
  simp only [under_lam]
  exact p _ (g.under ρ y)

end Matching.SelectorUse
