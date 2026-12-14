import LoftSub

namespace Matching.Loft

open Exposure (normal correct)
open SelectorUse (hold)

variable {Γ Δ Ξ Ω : Ctx} {a b c : Ty} {d i k : Nat}

open Star (U)

def round (d : Nat) (s : Slots i a k) (w : Tm Γ a) := raise s (lower d s w)

def spin (d : Nat) (b : Ty) (x : Tm Γ (b ⇒ .atom b.result)) := useOne d b (seeOne b x)

theorem round_conv (s : Slots i a k) {u v : Tm Γ a} (h : Conv u v) :
    Conv (round d s u) (round d s v) := raise_conv _ (lower_conv _ h)

theorem spin_app (x : Tm Γ (b ⇒ .atom b.result)) (t : Tm Γ b) :
    Conv (.app (spin d b x) t) (.app x (hold Γ b (drain d t))) := by
  refine (Conv.beta _ _).trans ?_
  erw [sub,drain_sub,sub_ren,sub_id]
  refine (Conv.beta _ _).trans ?_
  erw [sub,sub,sub_ren,sub_id,SelectorUse.sub_hold]; exact .refl _

theorem match_spin (x : Tm Γ (b ⇒ .atom b.result)) :
    MatchOp d x (spin d b x) := by
  intro Δ ρ u v h
  have e : ren ρ (spin d b x) = spin d b (ren ρ x) := by
    unfold spin
    have l : ren ρ (useOne d b (seeOne b x)) =
        sub (fun j => .var (ρ j)) (useOne d b (seeOne b x)) :=
      (sub_id _).symm.trans (sub_ren _ ρ _)
    erw [l,sub_useOne,sub_seeOne,← sub_ren _ ρ vars,sub_id]
  rw [e]
  exact ((Conv.refl _).app h).trans (spin_app _ _).symm

theorem round_op (s : Slots b.result a k) (v : Tm Γ ((b ⇒ .atom b.result) ⇒ a)) :
    Conv (round d (.op b s) v)
      (.lam (round d s (.app (ren shift v) (spin d b (.var .vz))))) := by
  unfold round
  erw [raise,lower_ren,lower]
  refine .lam (raise_conv _ ((Conv.beta _ _).trans ?_))
  erw [lower_sub,sub,sub_ren,sub_id,sub_useOne]
  exact .refl _

theorem round_leaf (s : Slots i a k) (j : Nat) (v : Tm Γ (.atom j ⇒ a)) :
    round d (.leaf j s) v =
      .lam (round d s (.app (ren shift v) (.con d))) := by
  unfold round
  rw [raise,lower,lower_ren]; rfl

end Matching.Loft
