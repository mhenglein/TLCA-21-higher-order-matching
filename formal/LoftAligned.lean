import LoftVoid

namespace Matching.Loft

open Exposure (normal correct)
open SelectorUse (hold)

variable {Γ Δ Ξ Ω : Ctx} {a b c : Ty} {d i k : Nat}

/-- One evaluation supplies the evidence for the equality of two others.
Only the first evaluation sees the actual arguments of an erased call. -/
def MatchOp (d : Nat) (x y : Tm Γ (a ⇒ .atom a.result)) :=
  ∀ {Δ} (ρ : Ren Γ Δ) (t u : Tm Δ a),
    Conv t (hold Δ a (drain d u)) → Conv (.app (ren ρ x) t) (.app (ren ρ y) u)

inductive Aligned (d : Nat) : {a : Ty} → Tm Δ a → Tm Ξ a → Tm Ξ a → Prop
  | rigid {a : Ty} {z : Tm Δ a} {x y : Tm Ξ a} {w : Tm Δ a}
      (m : Conv z w) (k : Head w) (g : (∀ c, (c,d) ∉ symbols w) → Conv x y) :
      Aligned d z x y
  | answer {i : Nat} {z : Tm Δ (.atom i)} {x y : Tm Ξ (.atom i)}
      (g : Clear d z → Conv x y) : Aligned d z x y
  | op {b : Ty} {z : Tm Δ (b ⇒ .atom b.result)} {x y : Tm Ξ (b ⇒ .atom b.result)}
      (h : b.order ≤ 2) (q : Shade d _ z) (l : MatchOp d x y) : Aligned d z x y

def Tests (d : Nat) (z : Sub Γ Δ) (e f : Sub Γ Ξ) :=
  ∀ {a} (x : Var Γ a), Aligned d (z x) (e x) (f x)

variable {z : Tm Δ a} {x y : Tm Ξ a}

theorem Aligned.rename (p : Aligned d z x y) (ρ : Ren Δ Γ) (τ : Ren Ξ Ω) :
    Aligned d (ren ρ z) (ren τ x) (ren τ y) := by
  cases p with
  | rigid m k g =>
    exact .rigid (m.rename ρ) ((Exposure.rename _ _).2.2.2 k)
      (fun r => (g (by rwa [(Exposure.rename _ _).2.1] at r)).rename τ)
  | answer g => exact .answer (fun r => (g ((Clear.ren ρ).mp r)).rename τ)
  | op h q l =>
    refine .op h (q.rename _) ?_
    intro _ υ t u v
    rw [ren_ren,ren_ren]
    exact l _ t u v

theorem Aligned.base {z : Tm Δ (.atom i)} {x y : Tm Ξ (.atom i)}
    (p : Aligned d z x y) (k : Clear d z) : Conv x y := by
  cases p with
  | rigid m h g => exact g (fun c l => (k.conv m) c ((Exposure.exposed h).2 l))
  | answer g => exact g k

def Tested (d : Nat) (z : Tm Δ a) (x y : Tm Ξ a) :=
  (Clear d z → Conv x y) ∧
  (a.order ≤ 2 → ¬ Shade d a z → Conv x (hold Ξ a (drain d y)))

theorem Aligned.agree {z : Tm Δ (.atom i)} {x y : Tm Ξ (.atom i)}
    (p : Aligned d z x y) : Tested d z x y :=
  ⟨p.base,fun _ h => p.base (Classical.byContradiction h)⟩

end Matching.Loft
