import VisitOrdered

namespace Matching.Visit

open TraceCut (params Trial Fits Ordered)
open StretchOps (maximum Succeeds count Suite)
open Matching.Callback (Matches)
open Ground (expense)

open Positive (Probe Passes)

variable {a : Ty} {P : Problem} {d : Nat}

theorem groups (m : a ∈ P.unknowns) (k : Restarts P a d) {t : Tm [] a} (l : Long t)
    (u : Uses P.alphabet t) {ps : List (Probe a)} (s : Suite (frame P.rhs) t ps) :
    ∃ w, Fits (budget P d) w ∧ Passes t w ps := by
  obtain ⟨v,o,rfl⟩ := TraceCut.opened t l
  have q : allowance P d a ≤ budget P d := le_peak (List.mem_map.mpr ⟨a,m,rfl⟩)
  have z := (Nat.max_le.mp q).1
  have y := Matching.Callback.wrap_uses _ _ _ u
  obtain ⟨w,e,p⟩ := (TraceCut.realize (ps := ps.map TraceCut.trial) z v).mpr
    (fun qs h => cover k m o y qs
      (Nat.le_trans h.length_le (by rw [List.length_map]; exact s.1))
      (fun r g => s.trials r (h.subset g)))
  refine ⟨_,TraceCut.wrapped a [] w (TraceCut.enough z) e,?_⟩
  intro j x
  exact (TraceCut.tested j v).trans (((p _ (List.mem_map_of_mem x)).symm).trans
    (TraceCut.tested j w).symm)

theorem one (m : a ∈ P.unknowns) (k : Restarts P a d)
    {t : Tm [] a} (h : Long t) (u : Uses P.alphabet t) :
    ∃ w : Tm [] a, Fits (budget P d) w ∧ Positive.Preserves (frame P.rhs) a []
      ((frame P.rhs).denote t) ((frame P.rhs).denote w) := by
  obtain ⟨ps,p,z⟩ := StretchOps.tests (frame P.rhs) t
  obtain ⟨w,q,g⟩ := groups m k h u p
  exact ⟨_,q,z w g⟩

end Matching.Visit
