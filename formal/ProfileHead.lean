import ProfilePrune
import ProfileSelect

/-! Along one path a retained relay at depth d spends one remaining
label. A deleted relay eliminates its entire callback block. The
original rigid-layer budget and optional atom ranks pay other costs. -/
namespace Matching.Profile

open Visibility (weight allowed largest next arity)
open Ground (expense)

def left (L : List Nat) (d : Nat) := (L.filter (fun j => decide (d ≤ j))).length

theorem left_le (L : List Nat) (d : Nat) :
    left L (d+1) + (if d ∈ L then 1 else 0) ≤ left L d := by
  induction L with
  | nil => simp [left]
  | cons x L ih =>
    by_cases e : d = x
    · subst x
      simp [left] at ih ⊢
      split at ih <;> omega
    · by_cases h : d < x
      · have t := Nat.le_of_lt h
        simpa [left,List.filter_cons,e,t,show d + 1 ≤ x from h,Nat.add_right_comm _ 1]
          using Nat.add_le_add_right ih 1
      · have u : ¬ d ≤ x := by omega
        have v : ¬ d+1 ≤ x := by omega
        simpa [left,e,u,v] using ih

def fuel (P : Problem) (r : Nat → Nat) (L : List Nat) (k j d : Nat) :=
  (k-j) * largest P (countFunctions r) + left L d * largest P (countFunctions r)

variable {P : Problem} {r : Nat → Nat} {L : List Nat} {k j d : Nat} {a b : Ty}
    {Γ : Ctx} {q : Bool}

theorem less : fuel P r L k j (d+1) ≤ fuel P r L k j d := by
  have h := left_le L d
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (show left L (d+1) ≤ left L d by omega)) _

theorem spend (p : d ∈ L) (m : a ∈ P.palette) :
    fuel P r L k j (d+1) + weight (countFunctions r) a ≤ fuel P r L k j d := by
  have h := left_le L d
  rw [ite_eq_left p] at h
  have u := Nat.mul_le_mul_right (largest P (countFunctions r)) h
  rw [Nat.succ_mul] at u
  have v := Visibility.weight_le (countFunctions r) m
  unfold fuel
  omega

theorem payment (e : next j q ≤ k) (m : a ∈ P.palette)
    (h : q = false → allowed (countFunctions r) false (a ⇒ b)) :
    fuel P r L k (next j q) (d+1) + weight (countFunctions r) a ≤
      fuel P r L k j d + r b.result := by
  have bound := Visibility.child_bound e m h
  have low := less (P := P) (r := r) (L := L) (k := k) (j := next j q) (d := d)
  change _ ≤ _ + r b.result at bound
  unfold fuel at *
  omega

inductive Paid (P : Problem) (r : Nat → Nat) (L : List Nat) (k j d : Nat)
    (Γ : Ctx) : Bool → {a : Ty} → Tm Γ a → Prop
  | ordinary {q : Bool} {a : Ty} {t : Tm Γ a}
      (m : a ∈ P.palette) (h : q = false → allowed (countFunctions r) false a)
      (w : Prefix P.alphabet (fuel P r L k j d + r a.result) t) : Paid P r L k j d Γ q t
  | special (i z : Nat) (x : Var Γ (Relay i z)) (m : Relay i z ∈ P.palette) :
      Paid P r L k j d Γ false (emit (enable L) d (.drop i z) x)

theorem Paid.base {i : Nat} {t : Tm Γ (.atom i)} (h : Paid P r L k j d Γ q t) :
    Small P.alphabet (fuel P r L k j d + weight (countFunctions r) (.atom i)) t := by
  cases h with
  | ordinary _ _ w =>
    simpa only [weight,arity,Nat.zero_add,countFunctions] using w.base

theorem Paid.app {f : Tm Γ (a ⇒ b)} {t : Tm Γ a} (g : Paid P r L k j d Γ q f)
    (e : next j q ≤ k)
    (p : a ∈ P.palette → (q = false → allowed (countFunctions r) true a) →
      Small P.alphabet (fuel P r L k (next j q) (d+1) + weight (countFunctions r) a) t) :
    Paid P r L k j d Γ q (.app f t) := by
  cases g with
  | ordinary m h w =>
    obtain ⟨u,v⟩ := palette_closed m
    have z := (p u (fun o => (h o).2.1)).weaken (payment e u h)
    have y := w.app z
    change Prefix _ (max (_ + r b.result) _) _ at y
    rw [Nat.max_self] at y
    exact .ordinary v (fun o => (h o).2.2) y
  | special i z x m =>
    obtain ⟨u,v⟩ := palette_closed m
    have t' := p u (fun _ => callback_ok r i z)
    change Small _ (fuel P r L k j (d+1) + weight (countFunctions r) (Callback i z)) t at t'
    apply Paid.ordinary v (fun _ => trivial)
    rw [emit]
    split
    · next a =>
      have pay := spend (P := P) (r := r) (k := k) (j := j) (of_decide_eq_true a) u
      obtain ⟨w,h,b,c,o⟩ := t'.weaken (Nat.le_trans pay (Nat.le_add_right _ (r i)))
      exact ⟨_,.app (.refl _) h,.app (.var _) b,⟨trivial,c⟩,
        Nat.max_le.mpr ⟨Nat.zero_le _,o⟩⟩
    · rw [callback_weight] at t'
      have h := less (P := P) (r := r) (L := L) (k := k) (j := j) (d := d)
      apply remove
      change Small _ (fuel P r L k j d + r i + z) t
      exact t'.weaken (by omega)

end Matching.Profile
