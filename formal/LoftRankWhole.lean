import LoftRankGuard

namespace Matching.Loft.Rank

open Side (scale rank)
open TraceCut (params)
open StretchOps (count Keep)
open Ground (expense)

def amount (P : Problem) (F : Frame) (a : Ty) :=
  total F (scale P F) (rank P) (count (params a []))

def ceiling (P : Problem) (F : Frame) := peak (P.unknowns.map (amount P F))

def budget (P : Problem) := ceiling P (frame P.rhs)

variable {P : Problem} {F : Frame} {a : Ty}

theorem closed_body (cap : Cap) (h : Applies P) (m : a ∈ P.unknowns)
    {t : Tm (params a []) (.atom a.result)} (l : Long t) (g : Uses P.alphabet t) :
    ∃ u, Long u ∧ Uses P.alphabet u ∧ Keep F (Visit.Fixed _) t u ∧
      count (params a []) + expense u ≤ ceiling P F := by
  have e := StretchOps.parameter (Γ := []) (Side.unknown m) (by intro _ x; cases x)
  obtain ⟨u,r,p,y,w⟩ := simultaneous cap (h a m) (Side.one _) (Side.symbols P F)
    (fun _ v => Side.scales (e v)) (Side.atom P F _) l g
  have q : amount P F a ≤ ceiling P F := le_peak (List.mem_map.mpr ⟨a,m,rfl⟩)
  exact ⟨u,r,p,y,Nat.le_trans w q⟩

theorem whole (cap : Cap) (F : Frame) (h : Applies P) (m : a ∈ P.unknowns) {t : Tm [] a}
    (l : Long t) (g : Uses P.alphabet t) :
    ∃ u : Tm [] a, Long u ∧ Uses P.alphabet u ∧ expense u ≤ ceiling P F ∧
      Positive.Preserves F a [] (F.denote t) (F.denote u) := by
  obtain ⟨v,j,rfl⟩ := TraceCut.opened t l
  obtain ⟨u,r,b,k,w⟩ := closed_body (F := F) cap h m j (Matching.Callback.wrap_uses _ _ _ g)
  obtain ⟨e,z,p,q⟩ := Side.close (P := P) (Γ := []) (a := a) r b k
  rw [← q] at w
  refine ⟨_,e,z,Nat.le_trans (Nat.le_add_left _ _) w,?_⟩
  let y : TraceCut.Trial [] := ⟨@empty []⟩
  have pr := p y (Visit.regular y)
  have eq : @y.give = @vars [] := by funext _ x; cases x
  rw [eq,sub_id,sub_id] at pr
  exact pr

/-- Replacing entire components preserves a single simultaneous
solution, with no restriction on nesting of unknown occurrences. -/
theorem affordable (cap : Cap) (h : Applies P) (s : Solvable P) :
    Ground.Affordable P (budget P) := by
  obtain ⟨_,yes⟩ := (eventually P).mp s
  obtain ⟨σ,e,g⟩ := search_iff.mp yes
  have each {a} (i : Var P.unknowns a) :=
    whole cap (frame P.rhs) h i.mem (g i).1 (g i).2.1
  let τ : Candidate P := fun i => Classical.choose (each i)
  refine ⟨τ,Positive.replace e (fun i => (Classical.choose_spec (each i)).2.2.2),?_⟩
  intro a i
  obtain ⟨l,u,w,_⟩ := Classical.choose_spec (each i)
  exact ⟨l,u,w⟩

end Matching.Loft.Rank
