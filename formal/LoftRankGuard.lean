import LoftRankBound

namespace Matching.Loft.Rank

open TraceCut (params)
open Side (rank ranked unknown)

def guard (P : Problem) :=
  P.unknowns.all (check false) && P.alphabet.all (fun e => arguments e.1)

def Applies (P : Problem) :=
  ∀ a ∈ P.unknowns, Scope P.alphabet (rank P) (params a [])

variable {P : Problem} {Γ : Ctx} {a : Ty}

theorem start (u : Scope P.alphabet (rank P) Γ) (g : a ∈ P.palette)
    (c : check false a = true) : Scope P.alphabet (rank P) (params a Γ) := by
  induction a generalizing Γ with
  | atom => exact u
  | arr a b _ ih =>
    obtain ⟨p,s⟩ := palette_closed g
    obtain ⟨_,k,l⟩ := check_arr.mp c
    exact ih (u.fresh (ranked p) k) s l

theorem applies (h : guard P = true) : Applies P := by
  intro a m
  obtain ⟨v,w⟩ := (Bool.and_eq_true _ _).mp h
  refine start ⟨(by intro _ i; cases i),?_⟩ (unknown m) (List.all_eq_true.mp v a m)
  intro t j p
  rcases p with y|⟨_,rfl,_⟩
  · have u : t ∈ P.palette := List.mem_flatMap.mpr
      ⟨t,List.mem_append_right _ (List.mem_map.mpr ⟨(t,j),y,rfl⟩),t.mem_pieces⟩
    exact ⟨ranked u,List.all_eq_true.mp w _ y⟩
  · exact ⟨Side.one _,rfl⟩

end Matching.Loft.Rank
