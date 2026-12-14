import StretchTop

namespace Matching.StretchOps

open Callback
open Ground (expense)
open Saturation (Form)
open CompleteHead (Clean ready)

def grow (F : Frame) (M z : Nat) := z + M + billAt F M (z + M)

def walk (F : Frame) (M : Nat) : Nat → Nat → Nat
  | 0, z => z
  | d+1, z => walk F M d (grow F M z)

variable {Γ : Ctx} {a b : Ty} {F : Frame} {M z d : Nat} {A : Sig} {B : Labels Γ}
  {q : Bool} {t : Tm Γ a} {f : Tm Γ (a ⇒ b)}

theorem walk_le (F : Frame) (M d z : Nat) : z ≤ walk F M d z := by
  induction d generalizing z with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (ih _)

theorem Stable.next (h : Stable F A B true t) (s : Alphabet F M A) (c : Context F M Γ)
    (v : Uses A t) (l : Long t) (r : Scale F M a) (e : count Γ ≤ z) :
    count Γ + span B t ≤ grow F M z :=
  have p := Nat.add_le_add e r.self.1
  Nat.le_trans (h.top s c v l r) (Nat.add_le_add p (bill_mono p))

theorem form_clean (l : Form t q) (v : Uses A t) : Clean A q t := by
  cases q
  · exact ⟨(ready _).2 l,v⟩
  · exact ⟨(ready _).1 l,v⟩

theorem form_app (l : Form (.app f t) q) : Head f ∧ Long t := by
  have h : Head (.app f t) := by
    cases q
    · exact l
    · change Long _ at l
      cases l with
      | base k => exact k
  cases h with
  | app k m => exact ⟨k,m⟩

theorem span_left (r : count Γ + span B (.app f t) ≤ z) : count Γ + span B f ≤ z := by
  rw [span] at r
  split at r
  · next h => rwa [no_span h]
  · exact Nat.le_trans (Nat.add_le_add_left (Nat.le_max_left _ _) _) r

theorem max_expense {n : Nat} (l : count Γ + expense f ≤ n) (r : count Γ + expense t ≤ n) :
    count Γ + expense (.app f t) ≤ n := by
  rw [expense]
  omega

end Matching.StretchOps
