import SelectorUseFull

namespace Matching.SelectorUse

open Profile (Mask Keeps full)
open Visit (size positive both_sizes)

variable {Γ Δ : Ctx} {a : Ty} {e : Env Γ Δ} {t : Tm Γ a}

theorem surplus (p : Static e) (l : Long t) (h : a.order ≤ 2) :
    Safe (size t) a (fun m => sub (e m) t) := by
  induction a generalizing Γ Δ with
  | atom => exact (scale t p).1 l
  | arr a b _ ih =>
    obtain ⟨u,v⟩ := Nat.max_le.mp h
    obtain ⟨i,rfl⟩ := low (Nat.le_of_succ_le_succ u)
    cases l with
    | lam l =>
      apply Safe.lam
      intro Ξ ρ x k
      simp only [under_lam]
      exact ih (p.enter ρ k) l v

theorem fixed (h : a.order ≤ 2) (l : Long t) : Safe (size t) a (fun _ => t) := by
  have w : Static (Δ := Γ) (Γ := Γ) (fun _ => vars) :=
    fun x => (Pays.fixed (t := .var x) (Head.var x)).lead
  exact (surplus w l h).change (fun m => by rw [sub_id]; exact .refl _)

/-- When the first-order template contains an application, its
fixed copy can be changed at one index to *any* program. -/
theorem switch (h : a.order ≤ 2) (l : Long t) (g : 2 ≤ size t)
    (u : Tm Γ a) (j : Nat) :
    Safe 1 a (fun m => if m j then t else u) := by
  apply (fixed h l).pay [j] g
  intro m k
  rw [ite_eq_left (k _ List.mem_cons_self)]
  exact .refl _

end Matching.SelectorUse
