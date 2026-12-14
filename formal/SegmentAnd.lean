import SegmentGates

namespace Matching.Segment

open Matching.Examples (A)
open Loft.Limit (D J S K Y)
open Profile (Mask Keeps full enable left)

variable {Γ Δ Ξ : Ctx} {a : Ty} {n j : Nat}

theorem finish (W : Tm Γ J) :
    Conv (endAt W) (.app (bit true) (carry W)) := by
  have e : Conv (endAt (.var .vz : Tm [J] J)) (.app (bit true) (carry (.var .vz))) :=
    conv_iff.mpr rfl
  have v := e.subst (slift (push W empty))
  simp only [end_sub,sub,closed_bit,carry_sub] at v
  exact v

/-- The action of each new layer, before applying to any particular W. -/
theorem meet (u v : Bool) (W : Tm Γ J) :
    Conv (.app (gate u) (.lam (.app (bit v) (carry W))))
      (.app (bit (u && v)) W) := by
  have e : Conv (.app (gate u) (.lam (.app (bit v) (carry (.var .vz : Tm [J] J)))))
      (.app (bit (u && v)) (.var .vz)) := by
    cases u <;> cases v <;> apply conv_iff.mpr <;>
      simp only [nf,gate,carry,bit,ren,shift,eval,extend] <;> rfl
  have h := e.subst (push W empty)
  simp only [sub,closed_gate,closed_bit,carry_sub] at h
  exact h

theorem higher {W : Tm Γ J} (l : Long W) :
    Long (ren shift (ren shift (ren shift W)) : Tm (D :: D :: S :: Γ) J) :=
  (Exposure.rename _ _).2.2.1 ((Exposure.rename _ _).2.2.1 ((Exposure.rename _ _).2.2.1 l))

theorem carry_long {W : Tm Γ J} (l : Long W) : Long (carry W) :=
  .lam (.base (.app (.var _) (.lam (.base (.app (.var _)
    (.base (.app (.var _) (.base (.app (.var _) (higher l))))))))))

theorem end_long {W : Tm Γ J} (l : Long W) : Long (endAt W) :=
  .base (.app (.var _) (.lam (.base (.app (.var _)
    (.lam (.base (.app (.var _) (.base (.app (.var _) (higher l))))))))))

end Matching.Segment
