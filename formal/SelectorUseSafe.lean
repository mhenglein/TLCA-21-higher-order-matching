import SelectorUseRead

namespace Matching.SelectorUse

open Profile (Mask Keeps full)
open Visit (size positive both_sizes)

variable {Γ Δ : Ctx} {a b : Ty} {n k : Nat} {v w : Family Γ a}

theorem Safe.drop (p : Safe n a v) (l : k ≤ n) : Safe k a v := by
  induction a generalizing Γ with
  | atom => exact p.read.drop l
  | arr _ _ _ ih => exact fun _ _ h => ih (p _ _ h)

theorem Safe.pay (p : Safe n a v) (L : List Nat)
    (l : L.length + k ≤ n) (e : ∀ m, Keeps m L → Conv (w m) (v m)) : Safe k a w := by
  induction a generalizing Γ with
  | atom =>
    obtain ⟨t,U,b,j,h⟩ := p.read
    refine ⟨_,L ++ U,b,by rw [List.length_append]; omega,?_⟩
    intro m g
    exact (e m fun _ q => g _ (List.mem_append_left _ q)).trans
      (h m fun _ q => g _ (List.mem_append_right _ q))
  | arr _ _ _ ih =>
    intro Δ ρ x h
    exact ih (p ρ _ h) (fun m y => (Conv.rename ρ (e m y)).app (.refl _))

theorem Safe.change (p : Safe n a v) (e : ∀ m, Conv (w m) (v m)) : Safe n a w :=
  p.pay [] (by simp) (fun m _ => e m)

theorem Safe.lam {x : Family (a :: Γ) b}
    (h : ∀ {Δ : Ctx} (ρ : Ren Γ Δ) (v : Family Δ a), Safe 1 a v →
      Safe n b (fun m => sub (single (v m)) (ren (rlift ρ) (x m)))) :
    Safe n (a ⇒ b) (fun m => .lam (x m)) := by
  intro Δ ρ v p
  exact (h ρ _ p).change (fun _ => .beta _ _)

theorem safe_var (i : Var Γ a) : Safe 1 a (fun _ => .var i) :=
  (Pays.fixed (t := .var i) (Head.var _)).safe

theorem safe_con (Γ : Ctx) (a : Ty) (i : Nat) : Safe 1 a (Γ := Γ) (fun _ => .con i) :=
  (Pays.fixed (t := (.con i : Tm Γ a)) (Head.con _)).safe

theorem term (t : Tm Γ a) (e : Env Γ Δ)
    (h : ∀ {b} (j : Var Γ b), Safe 1 b (fun m => e m j)) :
    Safe 1 a (fun m => sub (e m) t) := by
  induction t generalizing Δ with
  | var j => exact h j
  | con j => exact safe_con _ _ _
  | app f u l r => exact Safe.app (l _ h) (r _ h)
  | lam t ih =>
    apply Safe.lam
    intro Ξ ρ v g
    simp only [under_lam]
    apply ih
    intro b j
    cases j with
    | vz => exact g
    | vs j => exact (h j).weaken ρ

end Matching.SelectorUse
