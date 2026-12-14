import SelectorUseSeen

namespace Matching.SelectorUse

open Profile (Mask Keeps full)
open Visit (size positive both_sizes)

variable {Γ Δ : Ctx} {a b : Ty} {s : Seen Γ} {e : Env Γ Δ}
  {x : Var Γ a} {t : Tm Δ a} {p : Option (Pick a)}

theorem marked (s : Seen Γ) (x : Var Γ a) (p : Option (Pick a)) :
    mark s x p x = some p := by simp [mark,put]

theorem unchanged (s : Seen Γ) (x : Var Γ a) (p : Option (Pick a)) (y : Var Γ b)
    (k : ¬(a = b ∧ x.level = y.level)) : mark s x p y = s y := by simp [mark,put,k]

theorem solid (e : Env Γ Δ) (x : Var Γ a) (t : Tm Δ a) :
    (fun m => freeze e x t m x) = (fun _ => t) := by simp [freeze,put]

theorem other (e : Env Γ Δ) (x : Var Γ a) (t : Tm Δ a) (y : Var Γ b)
    (k : ¬(a = b ∧ x.level = y.level)) :
    (fun m => freeze e x t m y) = fun m => e m y := by simp [freeze,put,k]

theorem freeze_ok {m : Mask} (u : Conv (e m x) t) {c : Ty} (y : Var Γ c) :
    Conv (e m y) (freeze e x t m y) := by
  by_cases w : a = c ∧ x.level = y.level
  · obtain ⟨rfl,w⟩ := w
    cases Var.inj w
    exact (congrFun (solid e x t) m).symm ▸ u
  · rw [show freeze e x t m y = e m y from congrFun (other _ _ _ _ w) m]
    exact .refl _

theorem Ready.frozen (h : Ready s e) (o : a.order ≤ 2) (l : Long t) (b : 2 ≤ size t) :
    Ready (mark s x p) (freeze e x t) := by
  constructor
  · intro c y
    by_cases w : a = c ∧ x.level = y.level
    · obtain ⟨rfl,w⟩ := w
      cases Var.inj w
      rw [solid]
      exact (fixed o l).drop (positive _)
    · rw [other _ _ _ _ w]
      exact h.all _
  · intro c y r v j
    by_cases w : a = c ∧ x.level = y.level
    · obtain ⟨rfl,w⟩ := w
      cases Var.inj w
      rw [solid]
      exact switch o l b _ _
    · rw [other _ _ _ _ w]
      rw [unchanged _ _ _ _ w] at v
      exact h.openAt _ _ v j

end Matching.SelectorUse
