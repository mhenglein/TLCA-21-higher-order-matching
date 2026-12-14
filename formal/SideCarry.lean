import SideSelect

namespace Matching.Side

open Ground (expense)
open Visit (size positive both_sizes Valid Route Reserve)
open Matching.Callback (Batch blockFee)

variable {Γ : Ctx} {a b : Ty} {x : Tm Γ a} {t : Tm Γ b} {A : Sig} {r n : Nat}

theorem remaining (t : Tm Γ b) : b.order ≤ (initial t).order ∧
    number b ≤ number (initial t) ∧ (unary (initial t) = true → unary b = true) := by
  induction t with
  | var | con | lam => exact ⟨Nat.le_refl _,Nat.le_refl _,id⟩
  | app f t ih _ =>
    exact ⟨(Nat.max_le.mp ih.1).2,Nat.le_trans (Nat.le_add_right _ _) ih.2.1,
      fun h => (unary_arr (ih.2.2 h)).2⟩

theorem Select.rank (p : Select x t) : a.order < (initial t).order := by
  induction p with
  | @right b f h => exact (Nat.max_le.mp (remaining f).1).1
  | left _ _ ih => exact ih

theorem Select.terms (p : Select x t) (l : Head t) (u : Uses A t) :
    Long x ∧ Uses A x := by
  induction p with
  | right => exact ⟨(Visit.parts (q := false) l).2,u.2⟩
  | left _ _ ih => exact ih (Visit.parts (q := false) l).1 u.1

theorem Select.carry (p : Select x t) (l : Head t) (u : Uses A t)
    (v : Offers A r n x) :
    ∃ X, Edits A r n false t X ∧ Spine r Γ X := by
  induction p with
  | right =>
    obtain ⟨Y,h⟩ := v
    have c := (Visit.parts (q := false) l).1
    exact ⟨_,h.right c u.1,.app (spine _ c) h.good⟩
  | left _ _ ih =>
    obtain ⟨a,b⟩ := Visit.parts (q := false) l
    obtain ⟨_,h,q⟩ := ih a u.1
    exact ⟨_,h.left b u.2,.app q (steady _ _)⟩

end Matching.Side
