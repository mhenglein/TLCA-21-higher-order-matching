import LoftSmallSub

namespace Matching.Loft

open Visit (size Small)

variable {Γ Δ : Ctx} {i k : Nat} {a b : Ty} {A : Sig}

namespace SmallOps

theorem drain_conv {t u : Tm Γ a} (h : Conv t u) :
    Conv (drain 0 t) (drain 0 u) := by
  induction a with
  | atom => exact h
  | arr _ _ _ ih => exact ih (.app h (.refl _))

theorem drain_ren (ρ : Ren Γ Δ) (t : Tm Γ a) :
    ren ρ (drain 0 t) = drain 0 (ren ρ t) := by
  induction a with
  | atom => rfl
  | arr _ _ _ ih =>
    simp only [drain]
    erw [ih,ren,blank_zero,blank_zero,ren_spare]

theorem run_conv (s : Slots i a k) {t u : Tm Γ a} (h : Conv t u) :
    Conv (run 0 s t) (run 0 s u) := by
  induction s with
  | stop => exact h
  | leaf _ _ ih | op _ _ ih => exact ih (.app h (.refl _))

theorem blank_outcome (a : Ty) (ρ : Ren Γ Δ) :
    Outcome A 1 (ren ρ (blank 0 Γ a)) := by
  rw [blank_zero,ren_spare]
  exact .erase (.refl _) (Nat.zero_lt_succ _)

theorem drain_small {t : Tm Γ a} (l : Long t) (g : Uses A t) :
    Small A (size t) (drain 0 t) := by
  induction a with
  | atom => exact ⟨_,.refl _,l,g,Nat.le_refl _⟩
  | arr b _ _ ih =>
    obtain ⟨v,e,p,q,k⟩ := apply_input l g (blank_outcome b)
    obtain ⟨w,r,y,z,d⟩ := ih p q
    exact ⟨w,(drain_conv e).trans r,y,z,Nat.le_trans d k⟩

theorem probe_outcome (b : Ty) (ρ : Ren Γ Δ) :
    Outcome A 1 (ren ρ (probe 0 Γ b)) := by
  rw [probe,ren,drain_ren]
  apply Outcome.action
  intro x l g
  obtain ⟨v,e,p,q,k⟩ := drain_small l g
  refine ⟨v,(Conv.beta _ x).trans ?_,p,q,k⟩
  rw [drain_sub]
  exact e

theorem run_small (s : Slots i a k) {t : Tm Γ a} (l : Long t) (g : Uses A t) :
    Small A (size t) (run 0 s t) := by
  induction s with
  | stop => exact ⟨_,.refl _,l,g,Nat.le_refl _⟩
  | leaf j s ih =>
    obtain ⟨v,e,p,q,k⟩ := apply_input l g (blank_outcome (.atom j))
    obtain ⟨w,r,y,z,d⟩ := ih p q
    exact ⟨w,(run_conv s e).trans r,y,z,Nat.le_trans d k⟩
  | op b s ih =>
    obtain ⟨v,e,p,q,k⟩ := apply_input l g (probe_outcome b)
    obtain ⟨w,r,y,z,d⟩ := ih p q
    exact ⟨w,(run_conv s e).trans r,y,z,Nat.le_trans d k⟩

end SmallOps

/-- A callback with arbitrary operand types can be run with the default
operations without increasing its number of heads. -/
theorem shrink {t : Tm Γ a} (s : Slots i a k) (l : Long t) (g : Uses A t) :
    Small A (size t) (.app (drop 0 Γ s) t) := by
  obtain ⟨v,e,p,q,k⟩ := SmallOps.run_small s l g
  exact ⟨v,(drop_app s t).trans e,p,q,k⟩

end Matching.Loft
