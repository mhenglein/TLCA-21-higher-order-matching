import SideBudget
import StretchDecide

namespace Matching.Side

open Visit (Valid)
open StretchOps (maximum Succeeds)

variable {P : Problem} {b : Bool}

theorem applies (h : guard P = true) : Visit.Applies P (restarts P) := by
  intro a m t l u ps _ s _
  obtain ⟨v,e,g,q,y,k⟩ := pick l u ps s
  have j : ∀ r ∈ ps, Succeeds (frame P.rhs) v r := by
    intro r z
    have w := (q r z).semantic (frame P.rhs).interp (frame P.rhs).env
    unfold Succeeds Frame.observe Frame.denote
    rw [← w]
    exact s r z
  have c := StretchOps.parameter (Γ := []) (unknown m) (by intro _ x; cases x)
  have w : Valid (frame P.rhs) (maximum P) P.alphabet true v :=
    ⟨StretchOps.alphabet P,fun _ r => (StretchOps.extras (c r)).1,StretchOps.atomic P _,
      e,g,y.best j⟩
  have p : amount P a ≤ restarts P := le_peak (List.mem_map.mpr ⟨a,m,rfl⟩)
  exact ⟨_,e,g,q,y,enough w k (scope h m) (Nat.le_refl _) (one _) p⟩

def budget (P : Problem) := Visit.budget P (restarts P)
def solve (P : Problem) := Visit.solve P (restarts P)

theorem width (h : guard P = true) (p : Solvable P) : Live.ExistsWidth P (budget P) :=
  Visit.width (applies h) p

theorem solve_iff (h : guard P = true) : solve P = true ↔ Solvable P :=
  Visit.solve_iff (applies h)

def answer? (P : Problem) :=
  if guard P then some (solve P) else StretchOps.answer? P

theorem verdict (p : answer? P = some b) : b = true ↔ Solvable P := by
  rw [answer?] at p
  split at p
  · next h => cases p; exact solve_iff h
  · exact StretchOps.verdict p

theorem retains (p : StretchOps.answer? P = some b) : answer? P = some b := by
  rw [answer?]
  split
  · next h =>
    exact congrArg some (Bool.eq_iff_iff.mpr ((solve_iff h).trans (StretchOps.verdict p).symm))
  · exact p

end Matching.Side
