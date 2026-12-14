import LoftFinish

namespace Matching.Loft

open Profile (Mask Keeps full enable left)
open SelectorUse (Family Env)
open Saturation (Form)
open Visit (size positive both_sizes)

variable {Γ Δ Ξ Ω : Ctx} {a b c : Ty} {d i k j n : Nat}

open Profile (Relay Labels change add emit)

theorem untouched (t : Tm Γ a) (m : Mask) (p : Labels Δ) (ρ : Ren Γ Δ) (d : Nat)
    (w : ∀ {b} (x : Var Γ b), p (ρ x) = .keep) :
    change m p d (ren ρ t) = ren ρ t := by
  induction t generalizing Δ d with
  | var x => rw [ren,change,w x]; rfl
  | con => rfl
  | app _ _ l r => rw [ren,change,l _ _ _ w,r _ _ _ w]
  | lam x ih =>
    rw [ren,change]
    refine congrArg Tm.lam (ih _ _ _ ?_)
    intro _ j
    cases j with
    | vz => rfl
    | vs j => exact w j

theorem stable_lower (s : Slots i a k) (m : Mask) (p : Labels Δ) (n : Nat) :
    change m (add p .keep) n (lower d s (.var .vz)) = lower d s (.var .vz) := by
  let ρ : Ren [a] (a :: Δ) := rlift Positive.top
  have h : ∀ {b} (j : Var [a] b), add p .keep (ρ j) = .keep := by
    intro _ j
    cases j with
    | vz => rfl
    | vs j => cases j
  have e := untouched (lower d s (.var .vz)) m _ _ n h
  rw [lower_ren] at e
  exact e

theorem client_name (s : Slots i a k) (m : Mask) (p : Labels Δ)
    {x : Var Δ (Relay i k)} (e : p x = .drop i k) (n : Nat) (σ : Sub Δ Ξ) :
    Conv (sub σ (change m p n (client d s (.var x))))
      (if m n then client d s (σ x) else drop d Ξ s) := by
  have q : add p (.keep (a := a)) (Var.vs x) = .drop i k := e
  have r : change m p n (client d s (.var x)) =
      client d s (if m n then .var x else Profile.defaultRelay i k) := by
    rw [client,change,change,ren,change,shift,q,emit,stable_lower]
    split
    · rfl
    · have g : ren (shift : Ren Δ (a :: Δ)) (Profile.defaultRelay i k) =
          Profile.defaultRelay i k :=
        (sub_id _).symm.trans ((sub_ren _ _ vars).trans (Visit.substitute_default _))
      rw [client,g]
  rw [r,client_sub]
  split
  · exact .refl _
  · rw [Visit.substitute_default]
    exact while_off _ _ _

end Matching.Loft
