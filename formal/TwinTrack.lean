import TwinPair

namespace Matching.Twin.GroundProbe

open Examples
open Counting (D R)
open Choice (Duo Want)

/-- The two right observations use the same signal and children.
A unary input is tested at two different points. -/
def Track (b x y z : Note) : Prop :=
  Lane x → ∃ n, y = pow pushR n goal ∧ z = pow pushR n b

def Three (b : Note) : (a : Ty) → Letter a → Letter a → Letter a → Prop
  | .atom _, x, y, z => Track b x y z
  | a ⇒ c, f, g, h => ∀ x y z, Three b a x y z → Three b c (f x) (g y) (h z)

variable {Γ : Ctx} {a : Ty} {b : Note}

theorem muted_three (a : Ty) : Three b a (dim a) (dim a) (dim a) := by
  induction a with
  | atom => exact fun u => False.elim (outside u)
  | arr _ _ _ ih => exact fun _ _ _ _ => ih

theorem transfer (t : Tm Γ a) (e f g : Assignment Marks Γ)
    (p : ∀ {a} (j : Var Γ a), Three b a (e j) (f j) (g j)) :
    Three b a (eval muted e t) (eval muted f t) (eval muted g t) := by
  induction t with
  | var j => exact p j
  | con j => exact muted_three _
  | app _ _ l r => exact (l e f g p) _ _ _ (r e f g p)
  | lam t ih =>
    intro x y z h
    apply ih (extend x e) (extend y f) (extend z g)
    intro _ j
    cases j with
    | vz => exact h
    | vs j => exact p j

theorem left_three : Three b R (first true pushL goal) (first false pushL goal)
    (first false pushL goal) :=
  fun _ _ _ _ h => False.elim (no_left _ h)

theorem right_three : Three b R (last pushR) (last pushR) (last pushR) := by
  intro u v w h p
  obtain ⟨n,e,g⟩ := h _ _ _ (muted_three A) (lane_head p)
  exact ⟨n+1,congrArg pushR e,congrArg pushR g⟩

end Matching.Twin.GroundProbe
