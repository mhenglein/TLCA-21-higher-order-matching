import CompleteHeadBound
import RelayDecision

namespace Matching.CompleteHead

variable {P : Problem} {r : Nat → Nat} {b : Bool}

def solve (P : Problem) (r : Nat → Nat) := Live.solve P (budget P (countFunctions r))

theorem solve_iff {ps : Plans P.unknowns}
    (ok : GoodPlans P.alphabet ps) (g : Guarded P ps)
    (h : ∀ {a} (x : Var P.unknowns a), Budgeted (countFunctions r) a (ps x)) :
    solve P r = true ↔ Solvable P := by
  refine ⟨fun p => ?_,fun s => Live.from_expense (width ok g h s)⟩
  obtain ⟨σ,l,_⟩ := (Live.exact_width _ _).mp p
  exact ⟨σ,l⟩

def guard (P : Problem) (r : Nat → Nat) :=
  P.unknowns.all (feasible (countFunctions r)) && inspect P (proposal P (countFunctions r))

theorem auto (h : guard P r = true) : solve P r = true ↔ Solvable P := by
  obtain ⟨w,v⟩ := (Bool.and_eq_true _ _).mp h
  exact solve_iff (good P _) (guarded v) (fun i => funded _ _ _ (List.all_eq_true.mp w _ i.mem))

abbrev flat (_ : Nat) := 0
def compatible (P : Problem) := inspect P (proposal P (countFunctions flat))

theorem through_six (h : ∀ a ∈ P.unknowns, a.order ≤ 6) (c : compatible P = true) :
    solve P flat = true ↔ Solvable P :=
  auto ((Bool.and_eq_true _ _).mpr ⟨List.all_eq_true.mpr (fun a m => sixth (h a m)),c⟩)

def answer? (P : Problem) :=
  if guard P flat then some (solve P flat) else Relay.answer? P

theorem verdict (h : answer? P = some b) : b = true ↔ Solvable P := by
  rw [answer?] at h
  split at h
  · next p => cases h; exact auto p
  · exact Relay.verdict h

theorem retains (p : Relay.answer? P = some b) : answer? P = some b := by
  rw [answer?]
  split
  · next h => exact congrArg some (Bool.eq_iff_iff.mpr ((auto h).trans (Relay.verdict p).symm))
  · exact p

theorem total (p : guard P flat = true) :
    ∃ b, answer? P = some b ∧ (b = true ↔ Solvable P) :=
  ⟨_,by rw [answer?,ite_eq_left p],auto p⟩

end Matching.CompleteHead
