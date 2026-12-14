import LoftFirst

namespace Matching.Loft

open Exposure (normal correct)
open SelectorUse (hold)

variable {Γ Δ Ξ Ω : Ctx} {a b c : Ty} {d i k : Nat}

/-- Only a ground input is made private. A successful application of
one of the operations then sees a constant function as its operand. -/
theorem testing (t : Tm Γ a) (z : Sub Γ Δ) (e f : Sub Γ Ξ) (p : Tests d z e f) :
    (Long t → Tested d (sub z t) (sub e t) (sub f t)) ∧
    (Head t → Aligned d (sub z t) (sub e t) (sub f t)) := by
  induction t generalizing Δ Ξ with
  | var j => exact ⟨fun l => by cases l; exact (p j).agree,fun _ => p j⟩
  | con j =>
    refine ⟨?_,fun _ => .rigid (.refl _) (.con _) (fun _ => .refl _)⟩
    intro h
    cases h
    exact ⟨fun _ => .refl _,fun _ _ => .refl _⟩
  | app t u l r =>
    have k (h : Head (.app t u)) : Aligned d (sub z (.app t u))
        (sub e (.app t u)) (sub f (.app t u)) := by
      cases h with
      | app x y => exact ((l z e f p).2 x).use ((r z e f p).1 y)
    exact ⟨fun g => by cases g with | base h => exact (k h).agree,k⟩
  | lam t ih =>
    refine ⟨?_,by intro h; cases h⟩
    intro l
    cases l with
    | lam g =>
      exact ⟨fun h => .lam (((ih _ _ _ p.under).1 g).1 (Clear.lam.mp h)),
        first_lam p (fun r => (ih _ _ _ r).1 g)⟩

open Star (U)

/-- Supply a callback argument in terms of a unary operation. -/
def useOne (d : Nat) (b : Ty) (p : Tm Γ (U b.result)) : Tm Γ (b ⇒ .atom b.result) :=
  .lam (.app (ren shift p) (drain d (.var .vz)))

/-- Read a unary operation by passing a constant operand. -/
def seeOne (b : Ty) (p : Tm Γ (b ⇒ .atom b.result)) : Tm Γ (U b.result) :=
  .lam (.app (ren shift p) (hold _ b (.var .vz)))

def lower (d : Nat) : {i : Nat} → {a : Ty} → {k : Nat} → {Γ : Ctx} → Slots i a k →
    Tm Γ a → Tm Γ (Profile.Callback i k)
  | _, _, _, _, .stop _, v => v
  | _, _, _, _, .leaf _ s, v => lower d s (.app v (.con d))
  | _, _, _, _, .op b s, v =>
    .lam (lower d s (.app (ren shift v) (useOne d b (.var .vz))))

def raise : {i : Nat} → {a : Ty} → {k : Nat} → {Γ : Ctx} → Slots i a k →
    Tm Γ (Profile.Callback i k) → Tm Γ a
  | _, _, _, _, .stop _, v => v
  | _, _, _, _, .leaf _ s, v => .lam (raise s (ren shift v))
  | _, _, _, _, .op b s, v => .lam (raise s (.app (ren shift v) (seeOne b (.var .vz))))

end Matching.Loft
