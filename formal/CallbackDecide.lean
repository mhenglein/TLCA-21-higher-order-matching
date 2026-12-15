import CallbackBound
import CompleteHeadDecision

namespace Matching.Callback

variable {P : Problem} {b : Bool} {a : Ty}

def kind (a : Ty) :=
  decide (a.order ≤ 3) || decide (a = H a.result a.arity)

def accepts (a : Ty) := (TraceCut.params a []).all kind

def guard (P : Problem) := P.unknowns.all accepts

theorem kind_ok (h : kind a = true) : Kind a := by
  simp only [kind,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with h | e
  · exact .inl h
  · cases p : a.arity with
    | zero =>
      rw [p] at e
      have he := congrArg Ty.order e
      exact .inl (Nat.le_trans (Nat.le_of_eq he) (Nat.le_add_right 1 2))
    | succ m =>
      rw [p] at e; exact .inr ⟨_,_,e⟩

theorem applies (p : guard P = true) : Applies P :=
  fun a m _ u => kind_ok (List.all_eq_true.mp (List.all_eq_true.mp p a m) _ u)

theorem auto (p : guard P = true) : solve P = true ↔ Solvable P :=
  solve_iff (applies p)

def answer? (P : Problem) :=
  if guard P then some (solve P) else CompleteHead.answer? P

theorem verdict (p : answer? P = some b) : b = true ↔ Solvable P := by
  rw [answer?] at p
  split at p
  · next h => cases p; exact auto h
  · exact CompleteHead.verdict p

theorem retains (p : CompleteHead.answer? P = some b) : answer? P = some b := by
  rw [answer?]
  split
  · next h =>
    exact congrArg some (Bool.eq_iff_iff.mpr ((auto h).trans (CompleteHead.verdict p).symm))
  · exact p

theorem answers (p : guard P = true) : ∃ b, answer? P = some b ∧ (b = true ↔ Solvable P) :=
  ⟨_,by rw [answer?,ite_eq_left p],auto p⟩

end Matching.Callback
