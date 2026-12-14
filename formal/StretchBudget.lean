import StretchProbe

namespace Matching.StretchOps

open Callback
open TraceCut (params Fits)
open Positive (keys Probe Passes)

def Accepted (a : Ty) := ∀ b ∈ params a [], Kind b

def Applies (P : Problem) := ∀ a ∈ P.unknowns, Accepted a

def allowance (P : Problem) (a : Ty) :=
  need (frame P.rhs) (maximum P) (keys (frame P.rhs) a).rows.length (params a [])

def budget (P : Problem) := peak (P.unknowns.map (allowance P))

variable {Γ : Ctx} {a : Ty} {P : Problem}

theorem fits_body (m : a ∈ P.unknowns) (k : Accepted a) {t : Tm [] a} (l : Long t)
    (u : Uses P.alphabet t) {ps : List (Probe a)} (s : Suite (frame P.rhs) t ps) :
    ∃ w, Fits (budget P) w ∧ Passes t w ps := by
  obtain ⟨v,o,rfl⟩ := TraceCut.opened t l
  have f : a ∈ P.palette := List.mem_flatMap.mpr ⟨a,List.mem_append_left _ m,a.mem_pieces⟩
  have q : allowance P a ≤ budget P := le_peak (List.mem_map.mpr ⟨a,m,rfl⟩)
  have g := parameter (Γ := []) f (by intro _ h; cases h)
  obtain ⟨w,e,p⟩ := compress (alphabet P) (atomic P _) (fun _ h => extras (g h)) k v o
    (Callback.wrap_uses _ _ _ u) _ s.trials (by rw [List.length_map]; exact s.1) q
  have b : count (params a []) ≤ budget P := by unfold allowance need at q; omega
  refine ⟨_,TraceCut.wrapped a [] w b e,?_⟩
  intro j x
  exact (TraceCut.tested j v).trans ((p _ (List.mem_map_of_mem x)).trans
    (TraceCut.tested j w).symm)

theorem one (m : a ∈ P.unknowns) (k : Accepted a)
    {t : Tm [] a} (h : Long t) (u : Uses P.alphabet t) :
    ∃ w : Tm [] a, Fits (budget P) w ∧ Positive.Preserves (frame P.rhs) a []
      ((frame P.rhs).denote t) ((frame P.rhs).denote w) := by
  obtain ⟨ps,p,z⟩ := tests (frame P.rhs) t
  obtain ⟨w,q,d⟩ := fits_body m k h u p
  exact ⟨_,q,z w d⟩

end Matching.StretchOps
