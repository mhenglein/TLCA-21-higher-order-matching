import LoftRankLocal

namespace Matching.Loft.Rank

open Side (Select Least Schedule)
open Matching.Callback (blockFee)
open Visit (Valid)
open StretchOps (count)
open Ground (expense)

/-- A high step opens at most M function binders. A low step opens
none. Reserve the leading block separately from the steps below. -/
def Budget (F : Frame) (M : Nat) (t : Tm Γ a) (rs : List Nat) :=
  expense t ≤ blockFee a + rs.length * M ∧
  ∀ z, count Γ + blockFee a ≤ z → Schedule (allowance F M) (· + M) z rs

variable {Γ : Ctx} {a : Ty} {A : Sig} {F : Frame} {i M r : Nat} {rs : List Nat}
  {x : Tm Γ a} {t : Tm Γ (.atom i)}

theorem Budget.step (cap : Cap) (k : Select x t) (p : Lane t (r :: rs))
    (v : Valid F M A true t) (h : Least F A true t) (y : Budget F M x rs) :
    Budget F M t (r :: rs) := by
  have b := (k.valid v).scale.self.1
  constructor
  · rw [k.equal,List.length_cons,Nat.succ_mul,Nat.add_comm (rs.length * M),
      show blockFee (.atom i) = 0 from rfl,Nat.zero_add]
    exact Nat.le_trans y.1 (Nat.add_le_add_right b _)
  · intro z l
    exact .cons (p.local_bound cap v h l) (y.2 _ (Nat.add_le_add l b))

theorem Lane.budget (cap : Cap) {x : Tm Γ a} (p : Lane x rs)
    (v : Valid F M A true x) (h : Least F A true x) : Budget F M x rs := by
  induction p with
  | done e => exact ⟨by rw [e]; exact Nat.zero_le _,fun _ _ => .nil⟩
  | @lam Γ a b rs t _ ih =>
    obtain ⟨w,u⟩ := ih v.lam h.enter
    constructor
    · change expense t + Ground.charge a ≤ blockFee b + Ground.charge a + rs.length * M
      omega
    · intro z l
      change count Γ + (blockFee b + Ground.charge a) ≤ z at l
      exact u z (by rw [StretchOps.step_count]; omega)
  | low k d _ ih =>
    obtain ⟨w,u⟩ := ih (k.valid v) (k.least h v.form v.use)
    rw [Visit.inexpensive d] at w u
    exact ⟨by rw [k.equal]; exact w,u⟩
  | rigid k d c q ih =>
    exact Budget.step cap k (.rigid k d c q) v h (ih (k.valid v) (k.least h v.form v.use))
  | @call Γ i a rs n j x s u d q ih =>
    have k : Select x (.app (.var j) x) := .right (Nat.zero_le _)
    exact Budget.step cap k (.call s u d q) v h (ih (k.valid v) (k.least h v.form v.use))

end Matching.Loft.Rank
