import VisitSpine

namespace Matching.Visit

open Profile
open Saturation (Form)

def pad : Nat → Tm Γ a → Tm Γ a
  | 0, u => u
  | r+1, u => .app (.lam (.var .vz)) (pad r u)

variable {Ω Δ : Ctx} {a b : Ty} {p : Labels Ω} {σ : Sub Ω Δ} {A : Sig}
  {t : Tm Δ a} {u : Tm Ω a} {d r n j z : Nat} {q : Bool}

theorem pad_conv (u : Tm Ω a) (r : Nat) : Conv (pad r u) u := by
  induction r with
  | zero => exact .refl _
  | succ _ ih => exact (Conv.beta (.var .vz) _).trans ih

theorem change_pad (p : Labels Ω) (u : Tm Ω a) (m : Mask) (r d : Nat) :
    Conv (change m p d (pad r u)) (change m p (d+r) u) := by
  induction r generalizing d with
  | zero => exact .refl _
  | succ r ih =>
    rw [show d+(r+1) = d+1+r by omega]
    exact (Conv.beta (.var .vz) (change m p (d+1) (pad r u))).trans (ih _)

theorem fewer (L : List Nat) (a b : Nat) (h : a ≤ b) : left L b ≤ left L a := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih =>
    rename_i y
    exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (left_le L y)) ih

/-- The auxiliary term need not be long. Only the result after
installing the hosts and normalizing has a size requirement. -/
theorem Plan.pair {f : Tm Δ (a ⇒ b)} {g : Tm Ω (a ⇒ b)}
    (l : Form (.app f t) q) (h : Plan A p σ n d r false f g)
    (s : Plan A p σ j (d+1+(r-(d+1))) z true t u) :
    Plan A p σ (n+j) d z q (.app f t) (.app g (pad (r-(d+1)) u)) := by
  constructor
  · exact .app h.original (((pad_conv _ _).subst σ).trans s.original)
  · intro L
    obtain ⟨v,b,o,k,c,i⟩ := h.save L
    obtain ⟨w,a,y,g,m,e⟩ := s.save L
    rw [change,sub]
    refine ⟨_,.app b (((change_pad _ _ _ _ _).subst σ).trans a),unite l o y,⟨k,g⟩,
      Nat.add_le_add c m,?_⟩
    rw [both_sizes,both_sizes]
    intro p
    have := i (by omega)
    have := e (by omega)
    have := fewer L r (d+1+(r-(d+1))) (by omega)
    omega

end Matching.Visit
