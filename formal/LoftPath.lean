import LoftSlots

namespace Matching.Loft

open Profile (Mask Keeps full)
open SelectorUse (hold)

def gate (a : Ty) := decide (a.order ≤ 4)

/-- Count selected calls on one path. The selected heads are
already in scope at the start. Each selected call has one
argument, with slots as specified above. -/
inductive Along (Γ : Ctx) : {Δ : Ctx} → Ren Γ Δ → {a : Ty} → Tm Δ a → Nat → Prop
  | stop {Δ a} (ρ : Ren Γ Δ) (t : Tm Δ a) : Along Γ ρ t 0
  | left {Δ a b n} {ρ : Ren Γ Δ} {f : Tm Δ (a ⇒ b)} {u : Tm Δ a} :
      Along Γ ρ f n → Along Γ ρ (.app f u) n
  | right {Δ a b n} {ρ : Ren Γ Δ} {f : Tm Δ (a ⇒ b)} {u : Tm Δ a} :
      Along Γ ρ u n → Along Γ ρ (.app f u) n
  | lam {Δ a b n} {ρ : Ren Γ Δ} {t : Tm (a :: Δ) b} :
      Along Γ (fun x => .vs (ρ x)) t n → Along Γ ρ (.lam t) n
  | call {Δ a i k n} {ρ : Ren Γ Δ} {w : Tm Δ a}
      (x : Var Γ (a ⇒ .atom i)) (s : Slots i a k) (warrant : gate a = true) :
      Along Γ ρ w n → Along Γ ρ (.app (.var (ρ x)) w) (n+1)

def Cap := ∀ {Γ : Ctx} {A : Sig} {i n : Nat} {ps : List (TraceCut.Trial Γ)}
    {t : Tm Γ (.atom i)}, Visit.Minimum A ps t → Long t → Uses A t →
      Along Γ Visit.sameΓ t n → n ≤ 3 * Visit.cost ps t

end Matching.Loft
