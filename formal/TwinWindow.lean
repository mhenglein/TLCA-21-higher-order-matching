import TwinClean

namespace Matching.Twin.GroundProbe

open Examples
open Counting (D R)
open Choice (Duo Want)

inductive Raw (e f : Assignment Marks Γ) : {a : Ty} → Tm Γ a → Prop
  | key (j : Var Γ R) (p : j.level = 1) (h : e j = first true pushL goal)
     (w : f j = first false pushL goal) : Raw e f (.var j)

structure Window (e f : Assignment Marks Γ) : Prop where
  depth : 3 ≤ Γ.length
  left : ∀ {a} (i : Var Γ a), Clean a (e i)
  early : ∀ {a} (i : Var Γ a), i.level < 3 → Stable a (e i) (f i)
  ok : ∀ {a} (i : Var Γ a), Raw e f (.var i) ∨ (a.order ≤ 4 ∧ Pair a (e i) (f i))

variable {Γ : Ctx} {a : Ty} {e f : Assignment Marks Γ} {x y : Letter a}

theorem initial : Window (supply true) (supply false) := by
  refine ⟨Nat.le_refl _,clean_supply,fun i _ => column i,?_⟩
  intro _ j
  cases j with
  | vz => exact .inr ⟨by decide,sibling⟩
  | vs j =>
    cases j with
    | vz => exact .inl (.key _ rfl rfl rfl)
    | vs j =>
      cases j with
      | vz => exact .inr ⟨by decide,hosts⟩
      | vs j => cases j

theorem Window.enter (h : Window e f) (l : a.order ≤ 2) (p : Pair a x y) :
    Window (extend x e) (extend y f) := by
  constructor
  · exact Nat.le_succ_of_le h.depth
  · intro _ j
    cases j with
    | vz => exact low_pair l p
    | vs j => exact h.left j
  · intro _ j v
    cases j with
    | vz => exact False.elim (Nat.not_lt_of_le h.depth v)
    | vs j => exact h.early _ v
  · intro _ j
    cases j with
    | vz => exact .inr ⟨by omega,p⟩
    | vs j =>
      rcases h.ok j with z|z
      · cases z with
        | key j w u r => exact .inl (.key _ w u r)
      · exact .inr z

end Matching.Twin.GroundProbe
