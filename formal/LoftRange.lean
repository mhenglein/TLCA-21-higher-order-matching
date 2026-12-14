import LoftLimit

namespace Matching.Loft

open Rank

theorem Rank.accepted_order {a : Ty} (h : accepts a = true) : a.order ≤ 5 := by
  rcases Bool.or_eq_true _ _ |>.mp h with m|m
  · exact Nat.le_trans (of_decide_eq_true m) (by decide : 3 ≤ 5)
  · cases a with
    | atom => cases m
    | arr k b =>
      cases b with
      | atom =>
        have z : k.order ≤ 4 := of_decide_eq_true ((Bool.and_eq_true _ _).mp m).2
        exact Nat.max_le.mpr ⟨Nat.succ_le_succ z,by simp [Ty.order]⟩
      | arr => cases m

theorem Rank.domain_order {a : Ty} (h : check false a = true) : a.order ≤ 6 := by
  induction a with
  | atom => simp [Ty.order]
  | arr a b _ ih =>
    obtain ⟨_,m,n⟩ := check_arr.mp h
    have k : a.order ≤ 5 := by
      cases a with
      | atom => simp [Ty.order]
      | arr => exact accepted_order ((check_arr.mp m).1 rfl)
    exact Nat.max_le.mpr ⟨Nat.succ_le_succ k,ih n⟩

theorem Rank.symbol_order {a : Ty} (h : arguments a = true) : a.order ≤ 7 := by
  induction a with
  | atom => simp [Ty.order]
  | arr a b _ ih =>
    obtain ⟨m,n⟩ := (Bool.and_eq_true _ _).mp h
    exact Nat.max_le.mpr ⟨Nat.succ_le_succ (domain_order m),ih n⟩

theorem range {P : Problem} (h : guard P = true) :
    (∀ a ∈ P.unknowns, a.order ≤ 6) ∧ (∀ e ∈ P.alphabet, e.1.order ≤ 7) := by
  obtain ⟨a,b⟩ := (Bool.and_eq_true _ _).mp h
  exact ⟨fun _ k => domain_order (List.all_eq_true.mp a _ k),
    fun _ k => symbol_order (List.all_eq_true.mp b _ k)⟩

end Matching.Loft
