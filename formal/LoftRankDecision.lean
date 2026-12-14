import LoftRankWhole
import SideDecision

namespace Matching.Loft.Rank

variable {P : Problem} {b : Bool}

theorem width (cap : Cap) (h : Applies P) (s : Solvable P) : Live.ExistsWidth P (budget P) := by
  obtain ⟨σ,e,g⟩ := affordable cap h s
  refine ⟨σ,e,?_⟩
  intro a i
  obtain ⟨l,_,w⟩ := g i
  exact ⟨l,Visit.narrow _ (by rw [show StretchOps.count [] = 0 from rfl,Nat.zero_add]; exact w)⟩

def solve (P : Problem) := Live.solve P (budget P)

theorem solve_iff (cap : Cap) (h : Applies P) : solve P = true ↔ Solvable P :=
  (Live.exact_width P _).trans ⟨fun ⟨σ,s,_⟩ => ⟨σ,s⟩,width cap h⟩

theorem auto (cap : Cap) (h : guard P = true) : solve P = true ↔ Solvable P :=
  solve_iff cap (applies h)

def answer? (P : Problem) :=
  if guard P then some (solve P) else Side.answer? P

theorem verdict (cap : Cap) (p : answer? P = some b) : b = true ↔ Solvable P := by
  rw [answer?] at p
  split at p
  · next h => cases p; exact auto cap h
  · exact Side.verdict p

theorem retains (cap : Cap) (p : Side.answer? P = some b) : answer? P = some b := by
  rw [answer?]
  split
  · next h =>
    exact congrArg some (Bool.eq_iff_iff.mpr ((auto cap h).trans (Side.verdict p).symm))
  · exact p

end Matching.Loft.Rank
