import StretchWalk

namespace Matching.StretchOps

open Callback
open Ground (expense)
open Saturation (Form)

variable {Γ : Ctx} {a : Ty} {F : Frame} {M z d : Nat} {A : Sig} {B : Labels Γ}
  {q : Bool} {t : Tm Γ a}

/-- Following a branch costs one iteration only on entering an
argument of a cut head. Passing along its spine is free. -/
theorem segments (s : Alphabet F M A) (c : Context F M Γ) (l : Form t q)
    (v : Uses A t) (r : Scale F M a) (h : Stable F A B q t)
    (budget : count Γ + span B t ≤ z) (height : cuts B t ≤ d) :
    count Γ + expense t ≤ walk F M d z := by
  induction t generalizing q d z with
  | var | con => exact Nat.le_trans budget (walk_le _ _ _ _)
  | @lam a Γ b t ih =>
    cases q with
    | false => change Head _ at l; cases l
    | true =>
      change Long _ at l
      cases l with
      | lam l =>
        have e : count (a :: Γ) + span (under B a) t ≤ z := by
          rw [span,Nat.add_comm (span _ _),← Nat.add_assoc] at budget
          rw [step_count]; exact budget
        have w := ih (c.enter r.split.1) (q := true) l v r.split.2 h.lam e height
        rw [expense,Nat.add_comm (expense _),← Nat.add_assoc,← step_count]
        exact w
  | @app Γ a b f t ih iu =>
    obtain ⟨k,m⟩ := form_app l
    have ready := form_clean l v
    have p := scaled_head s c v.1 k
    obtain ⟨hl,hr⟩ := Nat.max_le.mp height
    refine max_expense (ih (q := false) c k v.1 p (h.left ready) (span_left budget) hl) ?_
    have ht := h.right ready
    rw [span] at budget
    cases e : stops B f with
    | false =>
      rw [ite_eq_right (by simp [e])] at budget
      exact iu (q := true) c m v.2 p.split.1 ht (Nat.le_trans
        (Nat.add_le_add_left (Nat.le_max_right _ _) _) budget)
        (Nat.le_trans (Nat.le_add_right _ _) hr)
    | true =>
      rw [e,Bool.toNat_true] at hr
      cases d with
      | zero => exact False.elim (Nat.not_succ_le_zero _ hr)
      | succ d =>
        exact iu (q := true) (d := d) (z := grow F M z) c m v.2 p.split.1 ht (ht.next s c v.2 m p.split.1
          (Nat.le_trans (Nat.le_add_right _ _) budget)) (Nat.le_of_succ_le_succ hr)

end Matching.StretchOps
