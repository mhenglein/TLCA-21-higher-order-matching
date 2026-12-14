import LoftCap
import LoftRankDecision

namespace Matching.Loft

variable {P : Problem} {a : Ty} {b : Bool}

abbrev guard := Rank.guard
abbrev solve := Rank.solve
abbrev budget := Rank.budget
abbrev answer? := Rank.answer?

theorem width (h : Rank.Applies P) (s : Solvable P) : Live.ExistsWidth P (budget P) :=
  Rank.width cap h s

theorem solve_iff (h : Rank.Applies P) : solve P = true ↔ Solvable P :=
  Rank.solve_iff cap h

theorem auto (h : guard P = true) : solve P = true ↔ Solvable P :=
  Rank.auto cap h

theorem verdict (p : answer? P = some b) : b = true ↔ Solvable P :=
  Rank.verdict cap p

theorem retains (p : Side.answer? P = some b) : answer? P = some b :=
  Rank.retains cap p

theorem whole (F : Frame) (h : guard P = true) (m : a ∈ P.unknowns) {t : Tm [] a}
    (l : Long t) (g : Uses P.alphabet t) :
    ∃ u : Tm [] a, Long u ∧ Uses P.alphabet u ∧ Ground.expense u ≤ Rank.ceiling P F ∧
      Positive.Preserves F a [] (F.denote t) (F.denote u) :=
  Rank.whole cap F (Rank.applies h) m l g

end Matching.Loft
