import ProfileCompress

/-! Applying the default to an actual callback saves its complete
block of leading lambdas. -/
namespace Matching.Profile

open Ground Star

variable {Γ Δ : Ctx} {K : Sig} {i k n : Nat}

theorem plug_sub (i k : Nat) (ρ : Sub Γ Δ) (w : Tm Γ (Callback i k)) :
    sub ρ (plug i k w) = plug i k (sub ρ w) := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih _

theorem plug_conv {v w : Tm Γ (Callback i k)} (h : Conv v w) :
    Conv (plug i k v) (plug i k w) := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih (.app h (.refl (.lam (.var .vz))))

theorem contract {v : Tm Γ (Callback i k)} (h : Long v) (g : Uses K v)
    (d : expense v ≤ n + k) : Small K n (plug i k v) := by
  induction k with
  | zero => exact ⟨v,.refl _,h,g,d⟩
  | succ k ih =>
    change Long (a := U i ⇒ Callback i k) v at h
    cases h with
    | lam l =>
      rename_i t
      let u : Tm Γ (U i) := .lam (.var .vz)
      have s : Simple (single u) := by
        intro _ j
        cases j with
        | vz => exact .inr (.identity i)
        | vs => exact .inl ⟨_,rfl⟩
      obtain ⟨w,q,m,b,c⟩ := (simple_term t g _ s).1 l
      change expense t + 1 ≤ n + (k+1) at d
      obtain ⟨y,r,e,f,z⟩ := ih m b (by omega)
      exact ⟨y,(plug_conv (k := k) ((Conv.beta t u).trans q)).trans r,e,f,z⟩

theorem remove {v : Tm Γ (Callback i k)} (p : Small K (n+k) v) :
    Prefix K n (.app (defaultRelay i k) v) := by
  obtain ⟨w,r,m,b,d⟩ := p
  obtain ⟨u,q,l,g,c⟩ := contract m b d
  have z : Conv (.app (defaultRelay i k) v) (plug i k v) := by
    unfold defaultRelay
    refine (Conv.beta _ _).trans ?_
    rw [plug_sub]
    exact .refl _
  cases l with
  | base h => exact ⟨_,z.trans ((plug_conv r).trans q),h,g,c⟩

open Visibility

theorem callback_weight (r : Nat → Nat) (i k : Nat) :
    weight (countFunctions r) (Callback i k) = k + r i := by
  have e : (Callback i k).result = i := by
    induction k with
    | zero => rfl
    | succ k ih => exact ih
  have h : arity (countFunctions r) (Callback i k) = k := by
    clear e
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg (·+1) ih
  rw [weight,e,h]
  rfl

theorem callback_ok (r : Nat → Nat) (i k : Nat) :
    allowed (countFunctions r) true (Callback i k) := by
  induction k with
  | zero => trivial
  | succ k ih => exact ⟨⟨by change 0 + r i ≤ r i; omega,trivial,trivial⟩,ih⟩

end Matching.Profile
