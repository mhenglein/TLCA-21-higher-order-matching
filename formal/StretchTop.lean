import StretchRates

namespace Matching.StretchOps

open Callback
open Ground (higher)
open CompleteHead (Clean ready)

abbrev count (Γ : Ctx) := (higher Γ).length

def cuts : {Γ : Ctx} → {a : Ty} → Labels Γ → Tm Γ a → Nat
  | _, _, B, .app f x => max (cuts B f) (cuts B x + (stops B f).toNat)
  | _, a ⇒ _, B, .lam t => cuts (under B a) t
  | _, _, _, .var _ | _, _, _, .con _ => 0

variable {Γ : Ctx} {a b : Ty} {F : Frame} {M : Nat} {A : Sig} {B : Labels Γ}
  {t : Tm Γ a}

theorem step_count (Γ : Ctx) (a : Ty) : count (a :: Γ) = count Γ + Ground.charge a :=
  Ground.higher_cons _ _

theorem Stable.top (h : Stable F A B true t) (s : Alphabet F M A)
    (c : Context F M Γ) (v : Uses A t) (l : Long t) (r : Scale F M a) :
    count Γ + span B t ≤ count Γ + blockFee a + billAt F M (count Γ + blockFee a) := by
  induction a generalizing Γ with
  | atom =>
    exact Nat.add_le_add_left (Nat.le_trans (h.ground s.symbols c.range v l) c.cost) _
  | arr a b _ ih =>
    cases l with
    | lam l =>
      have p := ih h.lam (c.enter r.split.1) v l r.split.2
      rw [step_count] at p
      rw [span]
      change _ ≤ count Γ + (blockFee b + Ground.charge a) +
        billAt F M (count Γ + (blockFee b + Ground.charge a))
      rw [Nat.add_comm (blockFee b),Nat.add_comm (span _ _)]
      simp only [← Nat.add_assoc]
      exact p

theorem no_span (h : stops B t = true) : span B t = 0 := by
  cases t with
  | var | con => rfl
  | lam => cases h
  | app =>
    rw [stops] at h
    rw [span,ite_eq_left h]

theorem scaled_head (s : Alphabet F M A) (c : Context F M Γ) (v : Uses A t)
    (l : Head t) : Scale F M a := by
  induction t with
  | var x => exact c _ x.mem
  | con j => exact s _ j v
  | lam => cases l
  | app _ _ ih _ =>
    cases l with
    | app k _ => exact (ih c v.1 k).split.2

end Matching.StretchOps
