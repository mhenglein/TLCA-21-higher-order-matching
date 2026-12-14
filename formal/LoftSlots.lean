import SelectorUseDepth
import SideSuite

namespace Matching.Loft

open Profile (Mask Keeps full)
open SelectorUse (hold)

/-- A callback can take ground arguments and any number of operations.
Each operation receives just one operand, itself of arbitrary type. -/
inductive Slots : Nat → Ty → Nat → Type
  | stop (i : Nat) : Slots i (.atom i) 0
  | leaf {i a k} (j : Nat) : Slots i a k → Slots i (.atom j ⇒ a) k
  | op {a k} (b : Ty) : Slots b.result a k →
      Slots b.result ((b ⇒ .atom b.result) ⇒ a) (k+1)

def blank (d : Nat) (Γ : Ctx) : (a : Ty) → Tm Γ a
  | .atom _ => .con d
  | a ⇒ b => .lam (blank d (a :: Γ) b)

def drain (d : Nat) : {a : Ty} → Tm Γ a → Tm Γ (.atom a.result)
  | .atom _, t => t
  | a ⇒ b, t => drain d (a := b) (.app t (blank d _ a))

def probe (d : Nat) (Γ : Ctx) (b : Ty) : Tm Γ (b ⇒ .atom b.result) :=
  .lam (drain d (.var .vz))

def run (d : Nat) : {i : Nat} → {a : Ty} → {k : Nat} →
    Slots i a k → Tm Γ a → Tm Γ (.atom i)
  | _, _, _, .stop _, w => w
  | _, _, _, .leaf _ s, w => run d s (.app w (.con d))
  | _, _, _, .op b s, w => run d s (.app w (probe d Γ b))

variable {Γ Δ : Ctx} {a b : Ty} {d i k : Nat}

def drop (d : Nat) (Γ : Ctx) (s : Slots i a k) : Tm Γ (a ⇒ .atom i) :=
  .lam (run d s (.var .vz))

theorem Slots.result (s : Slots i a k) : a.result = i := by
  induction s with
  | stop => rfl
  | leaf _ _ ih | op _ _ ih => exact ih

theorem blank_zero (Γ : Ctx) (a : Ty) : blank 0 Γ a = spare Γ a := by
  induction a generalizing Γ with
  | atom => rfl
  | arr _ _ _ ih => rw [blank,spare,ih]

theorem blank_sub (σ : Sub Γ Δ) (d : Nat) (a : Ty) :
    sub σ (blank d Γ a) = blank d Δ a := by
  induction a generalizing Γ Δ with
  | atom => rfl
  | arr _ _ _ ih => rw [blank,sub,blank,ih]

theorem drain_sub (σ : Sub Γ Δ) (t : Tm Γ a) : sub σ (drain d t) = drain d (sub σ t) := by
  induction a with
  | atom => rfl
  | arr _ _ _ ih => simp only [drain]; erw [ih,sub,blank_sub]

theorem run_sub (σ : Sub Γ Δ) (s : Slots i a k) (t : Tm Γ a) :
    sub σ (run d s t) = run d s (sub σ t) := by
  induction s with
  | stop => rfl
  | leaf _ _ ih => rw [run,run,ih]; rfl
  | op b _ ih =>
    rw [run,run,ih,sub,probe,sub,drain_sub]; rfl

theorem drop_sub (σ : Sub Γ Δ) (s : Slots i a k) :
    sub σ (drop d Γ s) = drop d Δ s := by
  rw [drop,drop,sub,run_sub]; rfl

theorem drop_app (s : Slots i a k) (t : Tm Γ a) :
    Conv (.app (drop d Γ s) t) (run d s t) := by
  refine (Conv.beta _ _).trans ?_
  rw [run_sub]; exact .refl _

end Matching.Loft
