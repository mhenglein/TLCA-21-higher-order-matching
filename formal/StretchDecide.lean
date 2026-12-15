import StretchWidthBound

namespace Matching.StretchOps

open Callback

variable {P : Problem} {b : Bool} {a : Ty}

def arityOf : Ty → Nat
  | (t ⇒ _) ⇒ _ => t.arity
  | _ => 0

def kind (a : Ty) :=
  decide (a.order ≤ 3) ||
    decide (a = Signal a.result ((arityOf a - 1) + 1) ((a.arity - 1) + 1))

def accepts (a : Ty) := (TraceCut.params a []).all kind

def guard (P : Problem) := P.unknowns.all accepts

theorem kind_iff : kind a = true ↔ Kind a := by
  simp only [kind,Bool.or_eq_true,decide_eq_true_eq]
  constructor
  · exact fun h => h.imp_right fun e => ⟨_,_,_,e⟩
  · rintro (h | ⟨i,r,m,rfl⟩)
    · exact .inl h
    right
    have u : arityOf (Signal i (r+1) (m+1)) = r+1 := by
      change (G i (r+1)).arity = _
      induction r with
      | zero => rfl
      | succ r ih => exact congrArg Nat.succ ih
    rw [signal_result,signal_arity,u]
    rfl

theorem applies_iff : guard P = true ↔ Applies P := by
  simp only [guard,accepts,List.all_eq_true,kind_iff]
  rfl

theorem auto (p : guard P = true) : solve P = true ↔ Solvable P :=
  solve_iff (applies_iff.mp p)

/-- Use the earlier direct bound when the unary-operation
guard already applies. -/
def dispatch (P : Problem) := if Callback.guard P then Callback.solve P else solve P

theorem dispatched (p : guard P = true) : dispatch P = true ↔ Solvable P := by
  rw [dispatch]
  split
  · next h => exact Callback.auto h
  · exact auto p

def answer? (P : Problem) :=
  if guard P then some (dispatch P) else Callback.answer? P

theorem verdict (p : answer? P = some b) : b = true ↔ Solvable P := by
  rw [answer?] at p
  split at p
  · next h => cases p; exact dispatched h
  · exact Callback.verdict p

theorem retains (p : Callback.answer? P = some b) : answer? P = some b := by
  rw [answer?]
  split
  · next h =>
    exact congrArg some (Bool.eq_iff_iff.mpr ((dispatched h).trans (Callback.verdict p).symm))
  · exact p

theorem answers (p : guard P = true) : ∃ b, answer? P = some b ∧ (b = true ↔ Solvable P) :=
  ⟨_,by rw [answer?,ite_eq_left p],dispatched p⟩

end Matching.StretchOps
