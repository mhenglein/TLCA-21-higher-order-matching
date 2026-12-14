import TwinThreshold

namespace Matching.Twin.GroundProbe

open Examples
open Counting (D R)
open Choice (Duo Want)

def Clean : (a : Ty) → Letter a → Prop
  | .atom _, u => ¬ Lane u
  | a ⇒ b, f => ∀ x, Clean a x → Clean b (f x)

variable {Γ : Ctx} {a : Ty} {v w : Letter a}

theorem dim_clean (a : Ty) : Clean a (dim a) := by
  induction a with
  | atom => exact outside
  | arr _ _ _ ih => exact fun _ _ => ih

theorem clean (t : Tm Γ a) (e : Assignment Marks Γ)
    (h : ∀ {a} (x : Var Γ a), Clean a (e x)) : Clean a (eval muted e t) := by
  induction t with
  | var x => exact h x
  | con => exact dim_clean _
  | app _ _ ih iu => exact (ih e h) _ (iu e h)
  | lam t ih =>
    intro x k
    apply ih (extend x e)
    intro _ j
    cases j with
    | vz => exact k
    | vs j => exact h j

theorem low_pair (l : a.order ≤ 2) (p : Pair a v w) : Clean a v := by
  induction a with
  | atom => exact p.1
  | arr a b _ ih =>
    obtain ⟨h,q⟩ := Nat.max_le.mp l
    intro x k
    refine ih (w := w (dim a)) q (p x (dim a) ?_)
    cases a with
    | atom i => exact ⟨k,fun _ h => nomatch h⟩
    | arr a b =>
      cases a <;> simp only [Ty.order] at h <;> omega

theorem clean_supply (j : Var Columns a) : Clean a (supply true j) := by
  cases j with
  | vz => exact fun r h m => h _ outside (lane_head m)
  | vs j =>
    cases j with
    | vz => exact fun _ _ => no_left _
    | vs j =>
      cases j with
      | vz => exact fun _ k _ l => k _ (fun _ h => l _ (fun _ _ => h))
      | vs j => cases j

end Matching.Twin.GroundProbe
