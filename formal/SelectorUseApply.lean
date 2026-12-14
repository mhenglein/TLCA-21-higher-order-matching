import SelectorUseRoot

namespace Matching.SelectorUse

open Profile (Mask Keeps full)
open Visit (size positive both_sizes)

open Visit (Small Prefix)

/-- Cost zero is permitted at a switched head. A projection
keeps just one argument. A spare consumes the first argument
budget, so the original head must have positive arity. -/
inductive Cost (A : Sig) (n : Nat) : {a : Ty} → Tm Γ a → Prop
  | plain {a} {t : Tm Γ a} : Prefix A n t → Cost A n t
  | proj {a} {t : Tm Γ a} (r : Pick a) : Conv t (r.term Γ) → Cost A n t
  | save {a} {t : Tm Γ a} {x : Tm Γ (.atom a.result)} :
      Conv t (hold Γ a x) → Small A n x → Cost A n t
  | zero {a b} {t : Tm Γ (a ⇒ b)} :
      Conv t (hold Γ (a ⇒ b) (.con 0)) → Cost A n t

variable {Γ : Ctx} {A : Sig} {n k i : Nat} {a b : Ty} {t : Tm Γ a} {f : Tm Γ (a ⇒ b)}

theorem raise_small (p : Small A n t) (l : n ≤ k) : Small A k t := by
  obtain ⟨w,e,h,g,c⟩ := p
  exact ⟨w,e,h,g,Nat.le_trans c l⟩

theorem Cost.use (h : Cost A n f) (p : Small A k t) :
    Cost A (n+k) (.app f t) := by
  cases h with
  | plain z => exact .plain (z.app p)
  | proj r e =>
    cases r with
    | here =>
      exact .save ((e.app (.refl _)).trans (here_app _)) (raise_small p (Nat.le_add_left _ _))
    | there y => exact .proj y ((e.app (.refl _)).trans (there_app _ _))
  | save q l =>
    exact .save ((q.app (.refl _)).trans (hold_app _ _)) (raise_small l (Nat.le_add_right _ _))
  | zero q =>
    obtain ⟨w,_,_,_,j⟩ := p
    exact .save ((q.app (.refl _)).trans (hold_app _ _))
      ⟨_,.refl _,.base (.con _),.inr ⟨_,rfl,rfl⟩,
        Nat.le_trans (Nat.le_trans (positive w) j) (Nat.le_add_left _ _)⟩

theorem Cost.base {t : Tm Γ (.atom i)} (p : Cost A n t) : Small A n t := by
  cases p with
  | plain h => exact h.base
  | proj s => cases s
  | save e h =>
    obtain ⟨w,c,l,g,b⟩ := h
    exact ⟨w,e.trans c,l,g,b⟩

end Matching.SelectorUse
