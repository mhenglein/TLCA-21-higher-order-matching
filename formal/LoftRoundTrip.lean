import LoftRounds

namespace Matching.Loft

open Exposure (normal correct)
open SelectorUse (hold)

variable {Γ Δ Ξ Ω : Ctx} {a b c : Ty} {d i k : Nat}

/-- If the operand type of every operation has only ground inputs,
any callback capable of returning a clean value after erasure survives
the round trip through a callback on unary operations. -/
theorem through (s : Slots i a k) (l : a.order ≤ 4) {w : Tm Γ a} (v : Long w)
    {z : Sub Γ Δ} {e f : Sub Γ Ξ} (p : Tests d z e f) (g : ¬ Shade d a (sub z w)) :
    Conv (sub e w) (round d s (sub f w)) := by
  induction s generalizing Γ Δ Ξ with
  | stop i => exact ((testing w z e f p).1 v).1 (Classical.byContradiction g)
  | leaf j s ih =>
    cases v with
    | lam v =>
      rename_i t
      obtain ⟨_,ρ,u,h,y⟩ := enter g
      rw [round_leaf]
      exact .lam ((ih (Nat.max_le.mp l).2 v
        (p.move ρ (y := .con d) (.answer (fun c => False.elim (h c)))) y).trans
        (round_conv s (app_sub t f shift _).symm))
  | op b s ih =>
    cases v with
    | lam v =>
      rename_i t
      obtain ⟨_,ρ,u,h,y⟩ := enter g
      obtain ⟨a,w⟩ := Nat.max_le.mp l
      have q : b.order ≤ 2 :=
        Nat.le_of_succ_le_succ ((Nat.max_le.mp (Nat.le_of_succ_le_succ a)).1)
      refine Conv.trans ?_ (round_op _ _).symm
      exact .lam ((ih w v (p.move ρ (.op q h (match_spin _))) y).trans (round_conv s (app_sub t f shift _).symm))

theorem round_trip (s : Slots i a k) (l : gate a = true) {w : Tm Γ a}
    (g : ¬ Shade d a w) : Conv w (round d s w) := by
  have u : Tests d (Γ := Γ) vars vars vars :=
    fun _ => .rigid (.refl _) (.var _) (fun _ => .refl _)
  obtain ⟨q,z⟩ := correct w
  have m : Conv w (sub vars (normal w)) := by rw [sub_id]; exact q
  exact m.trans ((through s (of_decide_eq_true l) z u (fun h => g (h.conv m.symm))).trans
    (round_conv s m.symm))

end Matching.Loft
