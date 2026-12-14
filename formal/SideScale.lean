import SideUniform

namespace Matching.Side

open StretchOps (Keep count Scale Alphabet parameter rate)
open TraceCut (params)

def scale (P : Problem) (F : Frame) := peak ((Ty.atom 0 :: P.palette).map (rate F))

def allowance (P : Problem) (F : Frame) (a : Ty) :=
  total F (scale P F) (rank P) (count (params a []))

def ceiling (P : Problem) (F : Frame) := peak (P.unknowns.map (allowance P F))

variable {P : Problem} {F : Frame} {a : Ty}

theorem atom (P : Problem) (F : Frame) (i : Nat) : Scale F (scale P F) (.atom i) := by
  intro a m
  obtain rfl : a = .atom i := List.mem_singleton.mp m
  have h : rate F (.atom 0) ≤ scale P F :=
    le_peak (List.mem_map.mpr ⟨_,List.mem_cons_self,rfl⟩)
  exact h

theorem scales (h : a ∈ P.palette) : Scale F (scale P F) a := by
  obtain ⟨t,m,k⟩ := List.mem_flatMap.mp h
  intro b w
  have e : b ∈ P.palette := List.mem_flatMap.mpr ⟨t,m,Ty.pieces_closed k w⟩
  exact le_peak (List.mem_map.mpr ⟨b,List.mem_cons_of_mem _ e,rfl⟩)

theorem symbols (P : Problem) (F : Frame) : Alphabet F (scale P F) P.alphabet := by
  intro a j h
  rcases h with t|⟨_,rfl,_⟩
  · exact scales (List.mem_flatMap.mpr
      ⟨a,List.mem_append_right _ (List.mem_map.mpr ⟨(a,j),t,rfl⟩),a.mem_pieces⟩)
  · exact atom _ _ _

theorem closed_body (h : guard P = true) (m : a ∈ P.unknowns)
    {t : Tm (params a []) (.atom a.result)} (l : Long t) (g : Uses P.alphabet t) :
    ∃ u, Long u ∧ Uses P.alphabet u ∧ Keep F (Visit.Fixed _) t u ∧
      count (params a []) + Ground.expense u ≤ ceiling P F := by
  have e := parameter (Γ := []) (unknown m) (by intro _ x; cases x)
  obtain ⟨u,r,p,y,w⟩ := simultaneous (scope h m) (one _) (symbols P F)
    (fun _ v => scales (e v)) (atom P F _) l g
  have q : allowance P F a ≤ ceiling P F := le_peak (List.mem_map.mpr ⟨a,m,rfl⟩)
  exact ⟨u,r,p,y,Nat.le_trans w q⟩

end Matching.Side
